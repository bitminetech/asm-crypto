import Models.RISCV64SailBoard
import Proofs.RISCV64.Caller

namespace Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)

/-- Placement of the four borrowed regions in the Sail board's ordinary RAM.
    Ziccif reads by aligned words, including the compressed return at 0x414.
    The executable grant therefore extends two bytes past the decoded text. -/
structure CallerPlacement (base : Addr) (s : CPU) (extent : Nat) : Prop where
  input : RAMWindow (s.reg 10) extent
  output : RAMWindow (s.reg 11) 32
  stack : RAMWindow (entryStack s) 480
  imageWindow : RAMWindow base image.size
  fetchExecutable : s.mem.canExec base (codeEnd + 2) = true

theorem sha_last_instruction : decodeAt 0x414 = some ⟨.ret, 2⟩ := by
  decide +kernel

theorem CallerPlacement.of_tail {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent)
    (input : RAMWindow (s.reg 10) extent) (output : RAMWindow (s.reg 11) 32)
    (stack : RAMWindow (entryStack s) 480) (imageWindow : RAMWindow base image.size)
    (tail : s.mem.canExec (base + BitVec.ofNat 64 codeEnd) 2 = true) :
    CallerPlacement base s extent := by
  refine ⟨input, output, stack, imageWindow, ?_⟩
  apply (allPerm_true_iff s.mem (·.x) base (codeEnd + 2)).mpr
  intro j within
  by_cases text : j < codeEnd
  · exact (allPerm_true_iff s.mem (·.x) base codeEnd).mp entry.textExecute j text
  · have rest := (allPerm_true_iff s.mem (·.x) (base + BitVec.ofNat 64 codeEnd) 2).mp
      tail (j - codeEnd) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega : codeEnd ≤ j)] at rest
    exact rest

/-- Placement and alignment of one data span, independently of its contents. -/
def DataPlacement : Access → Prop
  | .read a w | .write a w => RAMWindow a w.bytes ∧ a.toNat % w.bytes = 0
  | .fetch .. => False

private theorem InRegion.placed {base a : Addr} {length : Nat} {w : Width}
    (within : InRegion base length a w) (window : RAMWindow base length)
    (alignedBase : base.toNat % 8 = 0) :
    RAMWindow a w.bytes ∧ a.toNat % w.bytes = 0 := by
  obtain ⟨off, fits, alignedOff, rfl⟩ := within
  have positive : 0 < w.bytes := by cases w <;> decide
  have room := window.noWrap
  have offBound : off < 2 ^ 64 := by omega
  have sumBound : base.toNat + off < 2 ^ 64 := by omega
  refine ⟨window.offset fits positive, ?_⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offBound, Nat.mod_eq_of_lt sumBound]
  cases w <;> simp only [Width.bytes] at alignedOff ⊢ <;> omega

theorem CallerPlacement.covers_data {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent)
    (place : CallerPlacement base s extent) (a : Access) (cover : CallData base s message.bytes.size a) :
    DataPlacement a := by
  have grants := entry.decoded_layout.2
  obtain ⟨headerMinimum, _, _, countFits⟩ := entry.layout
  have headerFits : 24 ≤ extent := by have h := entry.accessible; omega
  have payloadFits : message.offset + message.bytes.size ≤ extent := by
    have h := entry.accessible
    omega
  have position : inputPayload s = s.reg 10 + BitVec.ofNat 64 message.offset := by
    unfold inputPayload
    rw [entry.offsetValue]
  cases a with
  | fetch => exact cover.elim
  | read a w =>
    rcases cover with stack | header | payload | imageRange
    · exact InRegion.placed stack place.stack grants.stackAligned
    · exact InRegion.placed header (place.input.prefix headerFits) grants.headerAligned
    · by_cases nonempty : 0 < message.bytes.size
      · have allocation : RAMWindow (inputPayload s) message.bytes.size := by
          rw [position]
          exact place.input.offset payloadFits nonempty
        exact InRegion.placed payload allocation grants.payloadAligned
      · obtain ⟨off, fits, _, _⟩ := payload
        have positive : 0 < w.bytes := by cases w <;> decide
        omega
    · exact InRegion.placed imageRange place.imageWindow grants.imageAligned
  | write a w =>
    rcases cover with stack | digest
    · exact InRegion.placed stack place.stack grants.stackAligned
    · exact InRegion.placed digest place.output grants.digestAligned

theorem CallerPlacement.data_trace {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent)
    (place : CallerPlacement base s extent) :
    ∀ a ∈ dataTrace (callCode message.bytes.size) s, DataPlacement a := by
  intro a observed
  exact place.covers_data entry a (call_data_footprint base s _ entry.decoded_layout.1 a observed)

theorem CallerPlacement.access_trace {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent)
    (place : CallerPlacement base s extent) :
    ∀ a ∈ accessTrace (callCode message.bytes.size) s, a.isData = true → DataPlacement a := by
  intro a visited kind
  apply place.data_trace entry a
  rw [dataTrace_eq]
  exact List.mem_filter.mpr ⟨visited, kind⟩

theorem permitted_step_exec (i : Instruction) (s : CPU) (a : Addr) (n : Nat) :
    (i.step s).mem.canExec a n = s.mem.canExec a n := by
  suffices permissions : ∀ p, (i.step s).mem.perm p = s.mem.perm p by
    unfold Arm64.Memory.canExec
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, permissions, ih]
  intro p
  rcases i with ⟨op, bytes⟩
  cases op
  case store w src r off => cases w <;>
    simp [Instruction.step, Width.store, Arm64.Memory.write32, Arm64.Memory.write64]
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

theorem run_keeps_exec (code : List Instruction) (s : CPU) (a : Addr) (n : Nat) :
    (run code s).mem.canExec a n = s.mem.canExec a n := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (run tail (i.step s)).mem.canExec a n = _
    rw [ih, permitted_step_exec]

private theorem decode_two_bytes {off : Nat} {i : Instruction}
    (decoded : decodeAt off = some i) : off + 2 ≤ codeEnd := by
  by_contra outside
  simp [decodeAt, decodeBytes, guard, Bind.bind, Option.bind, outside] at decoded

/-- A program counter reached by the recorded SHA image starts a four-byte
    window inside the borrowed image, and its fetch footprint is executable. -/
theorem decoded_fetch_placement {base pc : Addr} {m : Memory} {i : Instruction}
    (decoded : decodeAt (pc - base).toNat = some i)
    (imageInRAM : RAMWindow base image.size) (baseAligned : base.toNat % 8 = 0)
    (executable : m.canExec base (codeEnd + 2) = true) :
    FetchPlacement m pc := by
  let off := (pc - base).toNat
  have even := (decodeAt_range decoded).1
  have endFits : off + 4 ≤ codeEnd + 2 := by have h := decode_two_bytes decoded; omega
  have imageFits : codeEnd + 2 ≤ image.size := by decide +kernel
  have atPC : pc = base + BitVec.ofNat 64 off := (address_reconstruct base pc).symm
  have fits := imageInRAM.noWrap
  rw [atPC]
  refine ⟨?_, imageInRAM.offset (Nat.le_trans endFits imageFits) (by decide), ?_⟩
  · have small : off < 2 ^ 64 := (pc - base).isLt
    have sum : base.toNat + off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
    omega
  · apply (allPerm_true_iff m (·.x) (base + BitVec.ofNat 64 off) 4).mpr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff m (·.x) base (codeEnd + 2)).mp executable _ (by omega)

theorem CallerPlacement.fetch_at {base : Addr} {s : CPU} {message : Crypto.Reference.ByteList}
    {extent : Nat} (entry : CallerEntry base s message extent)
    (place : CallerPlacement base s extent) (done : List Instruction) (i : Instruction)
    (decoded : decodeAt ((run done s).pc - base).toNat = some i) :
    FetchPlacement (run done s).mem (run done s).pc := by
  apply decoded_fetch_placement decoded place.imageWindow entry.imageAligned
  rw [run_keeps_exec]
  exact place.fetchExecutable

theorem loaded_half (base : Addr) (m : Memory) (loaded : ImageLoaded base m)
    (off : Nat) (bound : off + 2 ≤ image.size) :
    m.read16 (base + BitVec.ofNat 64 off) =
      (image[off+1]!.toBitVec).append (image[off]!.toBitVec) := by
  unfold Arm64.Memory.read16
  rw [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [loaded (off + 1) (by omega), loaded off (by omega)]
  rfl

theorem loaded_instructionBits (base : Addr) (m : Memory) (loaded : ImageLoaded base m)
    (off : Nat) (bound : off + 4 ≤ image.size) :
    instructionBits m (base + BitVec.ofNat 64 off) =
      (if LeanRV64D.Functions.isRVC
        ((image[off+1]!.toBitVec).append (image[off]!.toBitVec)) then
          .F_RVC ((image[off+1]!.toBitVec).append (image[off]!.toBitVec))
        else .F_Base (imageWord off)) := by
  rw [instructionBits, loaded_half base m loaded off (by omega), loaded_word base m loaded off bound]

#print axioms sha_last_instruction
#print axioms CallerPlacement.of_tail
#print axioms CallerPlacement.data_trace
#print axioms CallerPlacement.fetch_at
#print axioms loaded_instructionBits

end Crypto.RISCV64.SailPort
