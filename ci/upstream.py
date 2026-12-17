"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.Small.common_subset",
    "Sauer.Small.large_common",
    "Sauer.Small.support_step",
    "Sauer.Small.support_bound",
    "Sauer.Small.Price.two",
    "Sauer.Small.Price.assigned",
    "Sauer.Small.assigned_hit",
    "Sauer.Small.oriented",
    "Sauer.Small.cyclic",
    "Sauer.Small.gate_three",
    "Sauer.Small.at_residue",
    "Sauer.Small.cone_size",
    "Sauer.Small.cone_pack",
    "Sauer.Small.cone_apart",
    "Sauer.Small.cone_cover",
    "Sauer.Small.four_sets_of_check",
    "Sauer.Small.erdos_719_of_check",
    "Sauer.Small.erdos_719_packing_of_check",
    "Sauer.Small.erdos_719_through_three",
    "Sauer.in_contact",
    "Sauer.long_contact",
    "Sauer.Pays.mono",
    "Sauer.mem_overlap",
    "Sauer.simplex",
    "Sauer.after_cover",
    "Sauer.partition_of_packing",
    "Sauer.erdos_719_of_cover",
    "Sauer.Small.Apart.disjoint",
    "Sauer.Small.Apart.mono",
    "Sauer.Small.Apart.combine",
    "Sauer.Small.pack_glue",
    "Sauer.Small.Paid.combine",
    "Sauer.Small.FourBound.components",
    "Sauer.Small.fresh_exists",
    "Sauer.Small.Good.dense",
    "Sauer.Small.FiniteCheck.gate",
    "Sauer.Small.FiniteCheck.bound",
    "Sauer.Small.through_three",
    "Sauer.Small.buy",
    "Sauer.Small.trichotomy",
    "Sauer.Small.AllRows.cover",
    "Sauer.Small.Peel.cover",
    "Sauer.Small.close_two",
    "Sauer.Small.area_mem",
    "Sauer.Small.Distant.flip",
    "Sauer.Small.Distant.card",
    "Sauer.Small.Distant.bound",
    "Sauer.Small.cover_by_areas",
    "Sauer.Small.Gate.implies_bound",
    "Sauer.Small.Good.sub",
    "Sauer.Small.Good.size",
    "Sauer.Small.Good.lift_subset",
    "Sauer.Small.Good.row_eq",
    "Sauer.Small.Good.family",
    "Sauer.Small.Good.row_count",
    "Sauer.Small.Good.inter",
    "Sauer.Small.Good.diff",
    "Sauer.Small.Good.contacts",
    "Sauer.Small.Good.pack",
    "Sauer.Small.Good.uniform",
    "Sauer.Small.Good.linked",
    "Sauer.Small.erase_image",
    "Sauer.Small.at_link",
    "Sauer.Small.at_link_size",
    "Sauer.Small.Local.restrict",
    "Sauer.Small.Local.base",
    "Sauer.Small.Local.down",
    "Sauer.Small.Local.of_small",
    "Sauer.Small.paid_empty",
    "Sauer.Small.pass_link",
    "Sauer.Small.ordered_transfer",
    "Sauer.Small.erdos_719_local",
    "Sauer.Small.erdos_719_eight",
    "Sauer.Touch.symm",
    "Sauer.self_touch",
    "Sauer.Touch.unique",
    "Sauer.Touch.keep",
    "Sauer.Touch.side",
    "Sauer.vanish",
    "Sauer.touching_face",
    "Sauer.Touch.common",
    "Sauer.pack_exists",
    "Sauer.Packed.add",
    "Sauer.MaximalSize.hit",
    "Sauer.Private.eq",
    "Sauer.Private.clear",
    "Sauer.Private.meet",
    "Sauer.marked",
    "Sauer.mark_sub",
    "Sauer.Private.share",
    "Sauer.Private.unique",
    "Sauer.Small.pair_cover",
    "Sauer.Small.mem_pending",
    "Sauer.Small.connector_inside",
    "Sauer.Small.Good.connector",
    "Sauer.Small.take_image",
    "Sauer.Small.Fresh.price",
    "Sauer.Small.Good.pays",
    "Sauer.Small.Fresh.peel",
    "Sauer.Small.Fresh.all_rows",
    "Sauer.Small.choose_low",
    "Sauer.Small.exchange",
    "Sauer.Small.option_of_private",
    "Sauer.Small.common_outside",
    "Sauer.Small.pending_mark",
    "Sauer.Small.pending_size",
    "Sauer.Small.Price.residual",
    "Sauer.Small.pending_close",
    "Sauer.Small.debt_sub",
    "Sauer.Small.pay_debt",
    "Sauer.Small.Good.digit_eq",
    "Sauer.Small.Good.level_eq",
    "Sauer.Small.Fresh.good",
    "Sauer.Small.Fresh.outside",
    "Sauer.Small.Fresh.valid"
}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "Consequences.lean").read_text()
    scope = "∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))), "
    hyp = r" \(checked : ∃ t, FiniteCheck 8 t\)"
    for name, assumption in (
        ("erdos_719_of_check"+hyp, "Local r 8 (simplices H r)"),
        ("erdos_719_packing_of_check"+hyp, "(∀ M ⊆ simplices H r, Packed M → M.card ≤ 8)"),
        ("erdos_719_through_three", "Local r 3 (simplices H r)"),
    ):
        require(statement(source,name) == scope + assumption + " →" + body,
                "Unexpected hypotheses or conclusion in " + name)
    print(f"Five definitions and the restricted #719 conclusions match Formal Conjectures at {rev}.")
    print("Both eight-row corollaries assume the explicit finite check. The three-row case does not.")

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
