import Proofs.AES128GCMAE.RISCVLengthCode
import Proofs.AES128GCMAE.RISCVHashEntry
import Proofs.AES128GCMAE.RISCVHashRun
import Proofs.AES128GCMAE.RISCVStages

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width Reg)
open Crypto.AES128CTR.RISCV64 (Op DataGrants runDecoded observations region_access_read region_access_write)
open Crypto.HMACSHA256 (regionSlice)
open AES128GHASH.RV64 (GhashOp OperandGrants storeOctets store_octets_effect stores_grants)

theorem aes_operand_grants (ops : List Op) (s : CPU) (rights : AES128GHASH.RV64.OperandGrants (ops.map GhashOp.aes) s) :
    DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨rights.1, ih (op.step s) rights.2⟩

private theorem length_value_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (work : WorkRegisters call.cpu s) : DataGrants lengthValues s := by
  have extent : 24 ≤ call.aadExtent := by
    obtain ⟨header, _, _, total⟩ := call.aadLayout
    have := call.aadSize
    omega
  have grant : (Access.read (s.reg 20#5 + 16#64) .double).permitted s.mem = true := by
    rw [work.associated]
    exact region_access_read _ _ call.aadAccess.valid (fun p h => path.keeps_read p (call.aadAccess.bytes p h))
      16 .double extent call.aadAligned (by decide)
  refine ⟨?_, rfl, rfl, rfl, trivial⟩
  change ((Access.read (s.reg 20#5 + 16#64) .double).permitted s.mem && true) = true
  simpa only [Bool.and_true] using grant

private theorem length_store_grants {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (address : s.reg 7#5 = wrapperStack call.cpu + 784#64)
    (src : Reg) (off : Nat) (size : off + 8 ≤ 16) (different : src ≠ 31#5) :
    DataGrants (storeOctets src 7 31 (BitVec.ofNat 64 off) 8) s := by
  apply aes_operand_grants
  apply stores_grants _ _ _ _ _ _ (by decide) (by decide) different (by decide)
  intro i bound
  let r := workSlot call.cpu 784 16
  have geom := work_slot_geometry call 784 16 (by decide)
  have grant := region_access_write s r geom.1
    (fun p h => path.keeps_write p (call.stackAccess.writes p (geom.2 p h))) (off + i) .byte
    (by change off + i + 1 ≤ 16; omega) (by exact Nat.mod_one _) (by exact Nat.mod_one _)
  change (Access.write (s.reg 7#5 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) .byte).permitted s.mem = true
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant

def lengthBody (s : CPU) : CPU :=
  runDecoded ciphertextLengthCode (runDecoded associatedLengthCode (runDecoded lengthValues s))

def lengthsEvents (s : CPU) : List (List Access) :=
  (((observations lengthValues s ++ observations associatedLengthCode (runDecoded lengthValues s)) ++
    observations ciphertextLengthCode (runDecoded associatedLengthCode (runDecoded lengthValues s))) ++
    observations lengthArgs (lengthBody s))

attribute [local irreducible] storeOctets

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3200000 in
theorem lengths_entry {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (pc : s.pc = wrapperPC base 0x102) (sp : s.reg 2#5 = wrapperStack call.cpu)
    (work : WorkRegisters call.cpu s) (payload : s.reg 23#5 = (ciphertextPayload call).base) :
    Serial base s (lengthsEvents s) (runDecoded lengthArgs (lengthBody s)) ∧
      PlacedHash call (workSlot call.cpu 784 16) 0x1a0 (runDecoded lengthArgs (lengthBody s)) := by
  let values := runDecoded lengthValues s
  let first := runDecoded associatedLengthCode values
  let both := lengthBody s
  have effect := length_values_effect s
  have cursor : values.pc = wrapperPC base 0x112 := effect.pc.trans (by rw [pc]; exact wrapper_pc_plus base 0x102 16)
  have ptr : values.reg 7#5 = wrapperStack call.cpu + 784#64 := effect.address.trans (congrArg (· + 784#64) sp)
  have vals := wrapper_segment call path rv_length_code.1 pc (length_value_grants call path work)
  have afterVals := path.add_wrapper vals
  have stores := store_octets_effect values 5#5 7#5 31#5 0 8 (by decide) (by decide) (by decide) (by decide)
  have rightsA : DataGrants associatedLengthCode values :=
    length_store_grants call afterVals ptr 5#5 0 (by decide) (by decide)
  have firstRun := wrapper_segment call afterVals rv_length_code.2.1 cursor rightsA
  have afterFirst := afterVals.add_wrapper firstRun
  have next : first.pc = wrapperPC base 0x152 := stores.pc.trans (by rw [cursor]; exact wrapper_pc_plus base 0x112 64)
  have firstPtr : first.reg 7#5 = wrapperStack call.cpu + 784#64 := stores.pointer.trans ptr
  have last := store_octets_effect first 6#5 7#5 31#5 8 8 (by decide) (by decide) (by decide) (by decide)
  have rightsC : DataGrants ciphertextLengthCode first :=
    length_store_grants call afterFirst firstPtr 6#5 8 (by decide) (by decide)
  have lastRun := wrapper_segment call afterFirst rv_length_code.2.2.1 next rightsC
  have afterLast := afterFirst.add_wrapper lastRun
  have endPC : both.pc = wrapperPC base 0x192 := last.pc.trans (by rw [next]; exact wrapper_pc_plus base 0x152 64)
  have args := wrapper_segment call afterLast rv_length_code.2.2.2 endPC (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩)
  have live (r : Reg) (a : r ≠ 31#5) (b : r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 29#5) :
      both.reg r = s.reg r :=
    (keeps_octet_register first 6 8 8 r a).trans ((keeps_octet_register values 5 0 8 r a).trans (keeps_length_register s r b))
  have argsEffect := length_args_effect both
  refine ⟨((vals.append firstRun).append lastRun).append args, place_hash call argsEffect ?_ ?_
    ((live 2#5 (by decide) (by decide)).trans sp) ⟨?_, ?_, ?_, ?_, ?_⟩ ((live 23#5 (by decide) (by decide)).trans payload)
    (last.pointer.trans firstPtr) rfl⟩
  · rw [endPC]
    exact wrapper_pc_plus base 0x192 0x131e
  · rw [endPC]
    exact wrapper_pc_plus base 0x192 14
  · exact (live 18#5 (by decide) (by decide)).trans work.iv
  · exact (live 19#5 (by decide) (by decide)).trans work.input
  · exact (live 20#5 (by decide) (by decide)).trans work.associated
  · exact (live 21#5 (by decide) (by decide)).trans work.output
  · exact (live 22#5 (by decide) (by decide)).trans work.count

end Crypto.AES128GCMAE.RISCV64
