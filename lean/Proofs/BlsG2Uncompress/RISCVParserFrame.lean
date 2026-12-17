import Proofs.BlsG2Uncompress.RISCVThroughParse

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG2Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

attribute [local irreducible] execute runCopy

theorem finite_parser_entry_outside (base : Addr) (s : CPU) (access : FiniteCopyAccess s)
    (p : Addr) (outside : ¬(Crypto.BlsFp12Conjugate.copiedRegion (s.reg 2#5 + 288#64) 12).Contains p) :
    (finiteParserEntered base s).mem.cells p = s.mem.cells p := by
  have mem : (finiteParserEntered base s).mem = (finitePrepared s).mem :=
    (entered_effect .parseHigh base (finitePrepared s)).memory
  let copied := runCopy (execute copySetup s) 12
  have facts := copied_encoding s access.sourceValid access.destValid access.separate
  have ne : p ≠ s.reg 2#5 + 288#64 := by
    intro eq
    apply outside
    rw [eq]
    simpa only [BitVec.add_zero] using
      (Crypto.ARM64.Imported.caller_region_contains_offset _ access.destValid 0 (by change 0 < 96; decide))
  rw [mem]
  change (execute clearFlags copied).mem.cells p = _
  rw [clear_flags_effect, facts.2]
  rw [Crypto.ARM64.Imported.cells_write8_outside _ _ _ _ ne, facts.1]
  exact Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ access.destValid p outside

open Crypto.Baseline (Region)
open Crypto.BlsFpFromBytes.StandardRISCV64 (stack_sub)
open Crypto.BlsFp12Conjugate (copiedRegion)

variable {base : Addr} {s t a b : CPU} {high : Bool} {events : List (List Crypto.RISCV64.Access)}

theorem copy_inside_parser (space : FiniteParserPlacement base s) {p : Addr}
    (inside : (copiedRegion (s.reg 2#5 + 288#64) 12).Contains p) :
    (finiteParserWorking s).Contains p := by
  have room := space.room
  have upper := space.upper
  have sub := stack_sub 240 room
  have add : (s.reg 2#5 + 288#64).toNat = (s.reg 2#5).toNat + 288 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 288 < 2^64), Nat.mod_eq_of_lt (by omega)]
  simp only [Region.Contains, copiedRegion, finiteParserWorking, sub, add] at inside ⊢
  omega

theorem ParserStep.keeps_outside (path : ParserStep base high a events b)
    (entry : ParserAt base s a high) (initial : ParseStart base s) (p : Addr)
    (outside : ¬(finiteParserWorking s).Contains p) : b.mem.cells p = a.mem.cells p := by
  have g := parser_geometry entry initial.space
  exact path.outside p (fun h => outside (g.outputInside p h)) (fun h => outside (g.stackInside p h))

theorem Parsing.outside (path : Parsing base s high events t) (initial : ParseStart base s)
    (p : Addr) (away : ¬(finiteParserWorking s).Contains p) : t.mem.cells p = s.mem.cells p := by
  induction path with
  | first _ parser _ =>
    exact (parser.keeps_outside (high_at base s initial.access) initial p away).trans
      (finite_parser_entry_outside base s initial.access p (fun h => away (copy_inside_parser initial.space h)))
  | @second _ _ _ middle _ front _ parser _ ih =>
    rw [parser.keeps_outside (low_at base (front.anchors initial.access)) initial p away,
      (entered_effect .parseLow base middle).memory]
    exact ih

theorem Stable.keeps_access (stable : Stable s t) (access : Crypto.RISCV64.Access)
    (allowed : access.permitted s.mem = true) : access.permitted t.mem = true := by
  cases access with
  | fetch p n =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun stable.permissions p) (·.x) p n
    simpa only [Crypto.RISCV64.Access.permitted, Arm64.Memory.canExec, same] using allowed
  | write p w =>
    have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (fun p => congrFun stable.permissions p)
      (fun p => p.w && !p.x) p w.bytes
    simpa only [Crypto.RISCV64.Access.permitted, Arm64.Memory.canWrite, same] using allowed
  | read p w =>
    simp only [Crypto.RISCV64.Access.permitted, Bool.and_eq_true] at allowed ⊢
    exact ⟨allowed.1, stable.keeps_read p w.bytes allowed.2⟩

#print axioms finite_parser_entry_outside
#print axioms copy_inside_parser
#print axioms ParserStep.keeps_outside
#print axioms Parsing.outside
#print axioms Stable.keeps_access

end Crypto.BlsG2Uncompress.RISCV64
