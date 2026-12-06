import Proofs.KzgShiftVals.RISCVFinish

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op Replay loaded CodeGrants decodeAt decoded fetch fetch_loaded loaded_after_instruction)
open Crypto.Keccak256 (instructionAt)
open Crypto.ARM64.Imported (address_reconstruct)

def fixedRegisters : List Reg := [3#5, 4#5]

private theorem options_fixed (i : Image) :
    ((Crypto.Poly1305.RISCV64.decoded i.bytes).map (fun rows => rows.all
      (fun row => fixedRegisters.all (fun r => !(row.2.target == some r))))) = some true := by
  cases i <;> decide +kernel

private theorem fetch_keeps (i : Image) {base : Addr} {s : CPU} {op : Op}
    (code : loaded i.bytes base s) (native : fetch i.bytes base s = some op)
    (r : Reg) (member : r ∈ fixedRegisters) : op.target ≠ some r := by
  let offset := (s.pc - base).toNat
  cases parsed : decodeAt i.bytes offset with
  | none =>
    change ((decodeAt i.bytes offset).bind _) = _ at native
    simp [parsed] at native
  | some found =>
    have pc : s.pc = base + BitVec.ofNat 64 offset :=
      (address_reconstruct base s.pc).symm
    have observed := fetch_loaded code pc (s.pc - base).isLt parsed
    have same : op = found := Option.some.inj (native.symm.trans observed)
    subst op
    unfold decodeAt instructionAt at parsed
    obtain ⟨sites, table, foundAt⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨entry, exactSite, exactOp⟩ := Option.bind_eq_some_iff.mp foundAt
    have present := List.mem_of_find?_eq_some exactSite
    have good := options_fixed i
    rw [table] at good
    have all := Option.some.inj good
    have allowed := List.all_eq_true.mp (List.all_eq_true.mp all entry present) r member
    have same : entry.2 = found := Option.some.inj exactOp
    rw [same] at allowed
    simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using allowed

private theorem replay_fixed (i : Image) {base : Addr} {s t : CPU} {ops : List Op}
    {trace : List (List Access)} (replay : Replay i.bytes base s ops trace t)
    (grant : CodeGrants i.bytes base s) (code : loaded i.bytes base s)
    (r : Reg) (member : r ∈ fixedRegisters) : t.reg r = s.reg r := by
  induction replay with
  | nil => rfl
  | @step before after op rest xs found allowed suffix ih =>
    exact (ih (grant.keep op) (loaded_after_instruction code grant allowed)).trans
      (op.keeps_register before r (fetch_keeps i code found r member))

theorem Path.fixed {base : Addr} {s t : CPU} {xs : List (List Access)}
    (path : Path base s xs t) (images : ∀ i : Image, loaded i.bytes (i.address base) s)
    (rights : ∀ i : Image, CodeGrants i.bytes (i.address base) s)
    (r : Reg) (member : r ∈ fixedRegisters) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | cons i replay rest ih =>
    have ranges j := (Path.single (base := base) i replay).keeps_code (rights j) (images j)
    exact (ih (fun j => (ranges j).2) (fun j => (ranges j).1)).trans
      (replay_fixed i replay (rights i) (images i) r member)

end Crypto.Kzg.ShiftVals.RISCV64
