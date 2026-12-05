import Proofs.BlsFp2Square.X86Leaf

namespace Crypto.BlsFp2Square.X86_64

open Crypto.BlsFp2Mul (fieldRegion read_field_agree)

open X86 Crypto.Baseline
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters addition_registers subtraction_registers multiplication_registers)
open Crypto.X86_64 (Event DataByte)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (DataPermitted pushed wordsAt savedBase constantWord pack_words)

private theorem window {a : Authority} {p : Val} {size : Nat} (write : Bool)
    (granted : ∀ j < size, canonical (p + BitVec.ofNat 64 j) = true ∧
      (if write then a.writable else a.readable) (p + BitVec.ofNat 64 j))
    (off width : Nat) (fits : off + width ≤ size) :
    DataPermitted a ⟨write, p + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, hj, rfl⟩
  change j < width at hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  cases write <;> exact granted (off + j) (by omega)

private theorem mul_grants {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr) :
    Crypto.BlsFpMul.X86_64.CallGrants c.authority (Image.montgomery.address c.cpu) (actualEntry site c.cpu curr) := by
  let entry := actualEntry site c.cpu curr
  have win := leaf_windows c site ptrs ready
  have store (j : Nat) (fit : j < 56) : (stackRegion c.cpu).Contains
      (savedBase entry + BitVec.ofNat 64 j) := by
    rw [child_base site ready ptrs]
    exact child_contained c _ (caller_region_contains_offset _ (child_valid c) _ (by change _ < 64; omega))
  refine ⟨window false win.left, window false win.right, window true win.writes, ?_, ?_, ?_, ?_⟩
  · intro off fits
    exact window (size := 56) false (fun j fit => c.readStack _ (store j fit)) off 8 fits
  · intro off fits
    exact window (size := 56) true (fun j fit => c.writeStack _ (store j fit)) off 8 fits
  · have link := window false win.link 0 8 (by decide)
    simpa only [BitVec.add_zero] using link
  · intro off width lower upper
    have split : off = Crypto.BlsFpMul.x86ModulusOffset + (off - Crypto.BlsFpMul.x86ModulusOffset) := by omega
    have addr : Image.montgomery.address c.cpu + BitVec.ofNat 64 off =
        (poolRegion c.cpu).base + BitVec.ofNat 64 (off - Crypto.BlsFpMul.x86ModulusOffset) := by
      conv => lhs; rw [split, BitVec.ofNat_add, ← BitVec.add_assoc, ← (exact_constants c.cpu).2.2]
    rw [addr]
    exact window (size := 56) false (pool_byte_access c) (off - Crypto.BlsFpMul.x86ModulusOffset) width (by omega)

private theorem pushed_words {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr) (r : Region)
    (valid : r.Valid) (sep : (childSpill c.cpu).Disjoint r) (full : 48 ≤ r.bytes) :
    wordsAt (pushed (actualEntry site c.cpu curr)).mem r.base = wordsAt (actualEntry site c.cpu curr).mem r.base := by
  have kept (off : Nat) (fits : off + 8 ≤ 48) := pushed_word c site ready ptrs r valid sep off (by omega)
  have z := kept 0 (by decide)
  change (pushed (actualEntry site c.cpu curr)).mem.readSize .q (r.base + 0#64) =
    (actualEntry site c.cpu curr).mem.readSize .q (r.base + 0#64) at z
  have zero := z
  simp only [BitVec.add_zero] at zero
  simp only [wordsAt, zero, kept 8 (by decide), kept 16 (by decide), kept 24 (by decide),
    kept 32 (by decide), kept 40 (by decide)]

attribute [local irreducible] actualEntry pushed

set_option maxRecDepth 18000 in
set_option maxHeartbeats 9500000 in
theorem run_multiply {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (op : site.op = .multiply) (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr)
    (placed : Placed c.cpu (actualEntry site c.cpu curr) c.authority) (pool : PoolReady c.cpu (actualEntry site c.cpu curr))
    (right : (memoryWords (actualEntry site c.cpu curr) (srcB (actualEntry site c.cpu curr))).value < modulus) :
    let entry := actualEntry site c.cpu curr
    let out := execute (leafCode .multiply) entry
    ∃ events, Path c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult .multiply entry out) ∧ CapturedRegisters entry out ∧ LeafObservation .multiply c.cpu c.authority entry events := by
  let entry := actualEntry site c.cpu curr
  let callee := Image.montgomery.address c.cpu
  have pc : entry.rip = callee := by
    have h := ready.callee
    rw [op] at h
    exact h
  have a := ready.left.trans (ptrs.resolve site.arguments.left)
  have b := ready.right.trans (ptrs.resolve site.arguments.right)
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have good := operand_fields c site
  have separated := child_apart_operands c site
  have pa : wordsAt (pushed entry).mem (entry.regs.get .rsi) = wordsAt entry.mem (entry.regs.get .rsi) := by
    rw [a]
    exact pushed_words c site ptrs ready (fieldRegion ((layout c.cpu).resolve site.arguments.left))
      good.1 separated.1 (by change 48 ≤ 48; decide)
  have pb : wordsAt (pushed entry).mem (entry.regs.get .rdx) = wordsAt entry.mem (entry.regs.get .rdx) := by
    rw [b]
    exact pushed_words c site ptrs ready (fieldRegion ((layout c.cpu).resolve site.arguments.right))
      good.2 separated.2 (by change 48 ≤ 48; decide)
  have poolApart : (childSpill c.cpu).Disjoint (poolRegion c.cpu) :=
    fun q both => c.stackPool q ⟨child_contained c q both.1, both.2⟩
  have keep (off : Nat) (fits : off + 8 ≤ 56) := pushed_word c site ready ptrs (poolRegion c.cpu) c.poolValid poolApart off fits
  have zero := keep 0 (by decide)
  change (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 0#64) =
    entry.mem.readSize .q ((poolRegion c.cpu).base + 0#64) at zero
  simp only [BitVec.add_zero] at zero
  have poolAddress : Crypto.BlsFpMul.X86_64.modulusAddress callee = (poolRegion c.cpu).base :=
    (exact_constants c.cpu).2.2.symm
  have input : Crypto.BlsFpMul.X86_64.Inputs entry callee := by
    refine ⟨ready.live, pc, ?_, ?_, ?_⟩
    · rw [Crypto.BlsFpMul.X86_64.modulusWords, poolAddress, zero]
      have k8 : (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 8#64) =
          entry.mem.readSize .q ((poolRegion c.cpu).base + 8#64) := keep 8 (by decide)
      have k16 : (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 16#64) =
          entry.mem.readSize .q ((poolRegion c.cpu).base + 16#64) := keep 16 (by decide)
      have k24 : (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 24#64) =
          entry.mem.readSize .q ((poolRegion c.cpu).base + 24#64) := keep 24 (by decide)
      have k32 : (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 32#64) =
          entry.mem.readSize .q ((poolRegion c.cpu).base + 32#64) := keep 32 (by decide)
      have k40 : (pushed entry).mem.readSize .q ((poolRegion c.cpu).base + 40#64) =
          entry.mem.readSize .q ((poolRegion c.cpu).base + 40#64) := keep 40 (by decide)
      rw [k8, k16, k24, k32, k40]
      exact pool.words
    · unfold constantWord
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← (exact_constants c.cpu).2.2, keep 48 (by decide)]
      exact pool.inverse
    · rw [pb, pack_words]
      exact right
  have result : Crypto.BlsFpMul.X86_64.resultRegion entry =
      fieldRegion ((layout c.cpu).resolve site.arguments.result) := by
    unfold Crypto.BlsFpMul.X86_64.resultRegion
    rw [d]
    rfl
  have frame := frame_stack site ready ptrs
  have win := leaf_windows c site ptrs ready
  obtain ⟨events, answer, path, effect, observation⟩ := execute_montgomery placed input (mul_grants c site ptrs ready)
    (by rw [frame]; exact child_valid c) (by rw [result]; exact result_field c site)
    (by rw [frame, result]; exact child_apart_destination c site) win.returnOK
  exact ⟨events, path, multiplication_value effect pa pb (by rw [d]; exact result_field c site), multiplication_registers effect, ⟨input, observation⟩⟩

end Crypto.BlsFp2Square.X86_64
