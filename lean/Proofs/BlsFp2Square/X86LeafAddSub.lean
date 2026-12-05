import Proofs.BlsFp2Square.X86Leaf

namespace Crypto.BlsFp2Square.X86_64

open Crypto.BlsFp2Mul (fieldRegion read_field_agree)

open X86 Crypto.Baseline
open Crypto.BlsFp2Mul.X86_64 (CapturedRegisters addition_registers subtraction_registers multiplication_registers)
open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 16000 in
theorem run_add {base : Val} (c : Invocation base) {curr : Cpu} (site : Site) (op : site.op = .add)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr)
    (placed : Placed c.cpu (actualEntry site c.cpu curr) c.authority) (pool : PoolReady c.cpu (actualEntry site c.cpu curr))
    (left : (memoryWords (actualEntry site c.cpu curr) (srcA (actualEntry site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry site c.cpu curr) (srcB (actualEntry site c.cpu curr))).value < modulus) :
    let entry := actualEntry site c.cpu curr
    let out := execute (leafCode .add) entry
    ∃ events, Path c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult .add entry out) ∧ CapturedRegisters entry out ∧ LeafObservation .add c.cpu c.authority entry events := by
  let entry := actualEntry site c.cpu curr
  have pc : entry.rip = Image.addition.address c.cpu := by
    have h := ready.callee
    rw [op] at h
    exact h
  have const : Crypto.BlsFpAdd.X86_64.constantAddr entry = (poolRegion c.cpu).base := by
    unfold Crypto.BlsFpAdd.X86_64.constantAddr
    rw [pc, ← (exact_constants c.cpu).1]
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have win := leaf_windows c site ptrs ready
  have boundary : Crypto.BlsFpAdd.X86_64.Boundary entry := by
    refine ⟨left, right, ?_, ?_, win.linkOutside, win.returnOK⟩
    · rw [const]; exact pool.words
    · intro i
      rw [const, d]
      exact pool_distance c site _ (by have := i.isLt; omega)
  have grants : Crypto.BlsFpAdd.X86_64.Grants (Image.addition.address c.cpu) c.authority 0 entry := by
    refine ⟨(placed.code .addition).code, fun _ => win.left, fun _ => win.right, ?_, win.writes, ?_, win.link⟩
    · intro j fits
      rw [← (exact_constants c.cpu).1]
      exact pool_byte_access c j (by omega)
    · intro j fits
      change canonical (entry.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
        c.authority.readable (entry.regs.get .rdi + BitVec.ofNat 64 j)
      rw [d]
      exact preliminary_bytes c site op j fits
  obtain ⟨events, path, observation, _⟩ := execute_add placed pc ready.live boundary grants c.wx
  exact ⟨events, path, addition_value entry ready.live boundary (by rw [d]; exact result_field c site), addition_registers entry ready.live, observation⟩

set_option maxRecDepth 16000 in
theorem run_subtract {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (op : site.op = .subtract) (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr)
    (placed : Placed c.cpu (actualEntry site c.cpu curr) c.authority) (pool : PoolReady c.cpu (actualEntry site c.cpu curr))
    (left : (memoryWords (actualEntry site c.cpu curr) (srcA (actualEntry site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry site c.cpu curr) (srcB (actualEntry site c.cpu curr))).value < modulus) :
    let entry := actualEntry site c.cpu curr
    let out := execute (leafCode .subtract) entry
    ∃ events, Path c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult .subtract entry out) ∧ CapturedRegisters entry out ∧ LeafObservation .subtract c.cpu c.authority entry events := by
  let entry := actualEntry site c.cpu curr
  have pc : entry.rip = Image.subtract.address c.cpu := by
    have h := ready.callee
    rw [op] at h
    exact h
  have const : Crypto.BlsFpSub.X86_64.modulusAddress entry.rip = (poolRegion c.cpu).base := by
    unfold Crypto.BlsFpSub.X86_64.modulusAddress
    rw [pc, ← (exact_constants c.cpu).2.1]
  have d := ready.destination.trans (ptrs.resolve site.arguments.result)
  have win := leaf_windows c site ptrs ready
  have apart : Crypto.BlsFpSub.X86_64.PoolOutside entry := by
    intro i j
    rw [const, d, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact pool_distance c site _ (by have := i.isLt; have := j.isLt; omega)
  have grants : Crypto.BlsFpSub.X86_64.Grants (Image.subtract.address c.cpu) c.authority 0 entry := by
    refine ⟨(placed.code .subtract).code, fun _ => win.left, fun _ => win.right, ?_, win.writes, win.link⟩
    intro j fits
    rw [← (exact_constants c.cpu).2.1]
    exact pool_byte_access c j (by omega)
  obtain ⟨events, path, observation, memory, live, returns, stack⟩ :=
    execute_subtract placed pc ready.live (by rw [const]; exact pool.words) apart win.linkOutside win.returnOK grants c.wx
  exact ⟨events, path, subtraction_value memory rfl left right stack returns live (by rw [d]; exact result_field c site),
    subtraction_registers entry ready.live, observation⟩

end Crypto.BlsFp2Square.X86_64
