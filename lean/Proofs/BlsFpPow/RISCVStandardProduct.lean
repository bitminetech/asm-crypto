import Proofs.BlsFpPow.RISCVStandardProductGrants

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (Inputs SerialResult poolAddress leftRegion rightRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (read_outside_stack savedMemory)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants loaded fragment_replay)

def childOutput (base : Addr) (site : Site) (s : CPU) : CPU :=
  Crypto.Poly1305.RISCV64.execute Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (entryState base site s)

private theorem external_word {base : Addr} {c : Invocation base} {s : CPU} (work : Working c s)
    (off : Nat) (inside : off + 8 ≤ 56) :
    s.mem.read64 ((poolArea base).base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 ((poolArea base).base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply work.external
  intro hits
  apply c.stackPool _ ⟨hits, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.pool.extent
  change off + i.val < 56
  have := i.isLt
  omega

private theorem external_pool {base : Addr} {c : Invocation base} {s : CPU} (work : Working c s) :
    readLimbs s.mem (poolArea base).base = modulusWords := by
  rw [← c.matchingPool]
  have a := external_word work 0 (by decide)
  simp only [(show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] at a
  unfold readLimbs
  rw [a, external_word work 8 (by decide), external_word work 16 (by decide),
    external_word work 24 (by decide), external_word work 32 (by decide), external_word work 40 (by decide)]

def RightCanonical {base : Addr} {c : Invocation base} (s : CPU) (slotId : Slot) : Prop :=
  (readLimbs s.mem (slot c.cpu slotId).base).value < modulus

set_option maxRecDepth 16000 in
theorem child_inputs {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) (canon : @RightCanonical base c s y) : Inputs (entryState base site s) := by
  let child := entryState base site s
  have memFields (cpu : CPU) (link target : Addr) : ({ cpu.put 1#5 link with pc := target } : CPU).mem = cpu.mem := rfl
  have memory : child.mem = s.mem := memFields s (returnAddress base site) (calleeBase base)
  have geometry := child_footprints c site args
  obtain ⟨_, _, _, right, _⟩ := child_geometry c site args
  have rightWords := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside child geometry.stack (rightRegion child)
    geometry.right geometry.rightSeparate (by change 48 ≤ 48; decide)
  have tableWords := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside child geometry.stack (constantRegion child)
    geometry.constants geometry.constantsSeparate (by change 48 ≤ 56; decide)
  have inverse := read_outside_stack child geometry.stack (constantRegion child) geometry.constants
    geometry.constantsSeparate 48 (by change 56 ≤ 56; decide)
  change readLimbs (savedMemory child) (poolAddress child) = readLimbs child.mem (poolAddress child) at tableWords
  have location : poolAddress child = (poolArea base).base := rfl
  change (savedMemory child).read64 (poolAddress child + 48#64) = child.mem.read64 (poolAddress child + 48#64) at inverse
  refine ⟨tableWords.trans ?_, inverse.trans ?_, ?_⟩
  · rw [location, memory]
    exact external_pool args.working
  · rw [location, memory]
    exact (external_word args.working 48 (by decide)).trans c.matchingInverse
  · change (readLimbs (savedMemory child) (rightRegion child).base).value < modulus
    rw [rightWords, right, memory]
    exact canon

set_option maxRecDepth 16000 in
theorem child_replay {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) (canon : @RightCanonical base c s y)
    (bytes : loaded Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s))
    (placement : ChunkCodePlacement Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s).mem) :
    ∃ trace answer, Replay Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) (entryState base site s)
      Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode trace (childOutput base site s) ∧
      SerialResult (entryState base site s) (childOutput base site s) answer := by
  let child := entryState base site s
  have room : child.mem.canExec (calleeBase base) (byteLength Crypto.BlsFpMul.Standard.riscvInstructions) = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j found
    exact (allPerm_true_iff _ _ _ _).mp placement.executable j (by omega)
  have code : CodeGrants Crypto.BlsFpMul.Standard.riscvInstructions (calleeBase base) child := ⟨c.childAligned, room⟩
  have entered : child.pc = calleeBase base + BitVec.ofNat 64 0 := by rw [(show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero]; rfl
  obtain ⟨trace, run⟩ := fragment_replay Crypto.BlsFpMul.RISCV64.StandardCall.image_checked entered bytes code
    (Crypto.BlsFpMul.RISCV64.StandardCall.call_grants child (child_grants c site args))
  obtain ⟨answer, effects⟩ := Crypto.BlsFpMul.RISCV64.StandardCall.serial_effect child (child_inputs c site args canon)
  exact ⟨trace, answer, run, effects⟩

end Crypto.BlsFpPow.RISCV64.Standard
