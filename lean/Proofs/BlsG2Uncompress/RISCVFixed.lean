import Proofs.BlsG2Uncompress.RISCVReplay
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)

def avoidsFixed (site : Nat × Op) : Bool :=
  site.2.registerTarget != some 3#5 && site.2.registerTarget != some 4#5

theorem wrapper_fixed :
    ((decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions).getD []).all
      avoidsFixed = true := by decide +kernel

theorem decode_fixed {off : Nat} {op : Op} (decoded : decodeAt off = some op)
    (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) : op.registerTarget ≠ some r := by
  unfold decodeAt instructionAt at decoded
  obtain ⟨sites, scanned, found⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨entry, selected, exactOp⟩ := Option.bind_eq_some_iff.mp found
  have present := List.mem_of_find?_eq_some selected
  have checked := wrapper_fixed
  rw [scanned] at checked
  have safe : avoidsFixed entry = true := List.all_eq_true.mp checked entry present
  have eq : entry.2 = op := Option.some.inj exactOp
  simp only [avoidsFixed, eq, Bool.and_eq_true, bne_iff_ne] at safe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at fixed
  rcases fixed with rfl | rfl
  · exact safe.1
  · exact safe.2

theorem fetched_decoded {base : Addr} {s : CPU} {op : Op}
    (image : CodeLoadedAt base s) (fetched : fetch base s = some op) :
    decodeAt (s.pc - base).toNat = some op := by
  have h := fetched
  unfold fetch at h
  obtain ⟨actual, decoded, _⟩ := Option.bind_eq_some_iff.mp h
  have pc : s.pc = base + BitVec.ofNat 64 (s.pc - base).toNat := by
    rw [BitVec.ofNat_toNat]
    change s.pc = base + (s.pc - base)
    bv_omega
  have same := fetch_loaded image pc (s.pc - base).isLt decoded
  exact decoded.trans (same.symm.trans fetched)

theorem Replay.fixed {base : Addr} {s t : CPU} {events : List (List Access)}
    (path : Replay base s events t) (image : CodeLoadedAt base s)
    (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) : t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @step s t op events fetched grants tail ih =>
    exact (ih (image.after_step grants)).trans
      (op.keeps_register s r (decode_fixed (fetched_decoded image fetched) r fixed))

#print axioms wrapper_fixed
#print axioms decode_fixed
#print axioms fetched_decoded
#print axioms Replay.fixed

end Crypto.BlsG2Uncompress.RISCV64
