import Proofs.SHA512Block.RISCV64SegmentAccess
import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.BlsFpInverse.RISCV64.Standard


open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Keccak256 (byteLength CodeLoaded)
open Crypto.ARM64.Imported (allPerm_true_iff)

private theorem observedHead (o : Op) (s : CPU) :
    o.accesses s = .fetch s.pc o.width :: (o.accesses s).drop 1 := by
  cases o with
  | core ext =>
    cases ext with
    | core instruction => cases instruction <;> rfl
    | addImmediateWord => rfl
  | mul | sltu => rfl

private theorem observeData_member (code : List Op) (s : CPU) (event : List Access)
    (step : event ∈ observations code s) (a : Access) (present : a ∈ event) (data : a.isData = true) :
    a ∈ dataEvents code s := by
  induction code generalizing s with
  | nil => simp [observations] at step
  | cons op rest ih =>
    rcases List.mem_cons.mp step with head | later
    · subst event
      rw [observedHead op s] at present
      rcases List.mem_cons.mp present with fetched | access
      · subst a
        contradiction
      · exact List.mem_append_left _ access
    · exact List.mem_append_right _ (ih _ later)

set_option maxRecDepth 8192 in
theorem segmentFromLoadedText {s : CPU} (base : Addr) (leading image trailing : List (Array UInt8)) (code : List Op)
    (pc : s.pc = base + BitVec.ofNat 64 (byteLength leading)) (aligned : s.pc.toNat % 2 = 0)
    (program : loaded (leading ++ image ++ trailing) base s)
    (extent : Nat) (window : RAMWindow base extent) (exec : s.mem.canExec base extent = true)
    (within : byteLength leading + byteLength image + 2 ≤ extent)
    (packed : ∀ parcel ∈ image, ChunkPacked parcel)
    (permitted : ∀ a ∈ dataEvents code s, a.permitted s.mem = true)
    (dataRAM : ∀ a ∈ dataEvents code s, RAMWindow a.span.1 a.span.2) :
    SegmentAccess image code s (execute code s) := by
  have segment : loaded image s.pc s := by
    intro j bound
    have index : byteLength leading + j < byteLength (leading ++ image ++ trailing) := by
      simp only [byteLength, List.flatMap_append, List.length_append] at *
      omega
    have value := program _ index
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [value]
    have fit : j < (image.flatMap Array.toList).length := bound
    have whole : byteLength leading + j < ((leading.flatMap Array.toList) ++
        ((image.flatMap Array.toList) ++ (trailing.flatMap Array.toList))).length := by
      simp only [List.length_append, byteLength] at *
      omega
    simp only [List.flatMap_append, List.append_assoc]
    rw [getElem!_pos ((leading.flatMap Array.toList) ++ ((image.flatMap Array.toList) ++ (trailing.flatMap Array.toList))) _ whole,
      getElem!_pos (image.flatMap Array.toList) _ fit]
    rw [List.getElem_append_right (by change byteLength leading ≤ _; omega)]
    simp only [byteLength, Nat.add_sub_cancel_left]
    exact List.getElem_append_left fit
  have codePerm (n : Nat) (fit : byteLength leading + n ≤ extent) : s.mem.canExec s.pc n = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j bound
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp exec _ (by omega)
  refine ⟨segment, ⟨aligned, codePerm _ (by omega)⟩, data_grants_of_events code s permitted, ?_, ?_⟩
  · refine ⟨?_, codePerm _ (by omega), packed⟩
    rw [pc]
    exact window.offset (by omega) (by omega)
  · intro es path
    rw [path.observations_eq]
    intro event inside a present isData
    exact dataRAM a (observeData_member code s event inside a present isData)

end Crypto.BlsFpInverse.RISCV64.Standard
