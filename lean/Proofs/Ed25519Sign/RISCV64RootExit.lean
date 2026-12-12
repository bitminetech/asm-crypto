import Proofs.Ed25519Sign.RISCV64ChildStage

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (savedBase execute scalar Op callerEnter caller_enter_execution caller_enter_saved PublicFlow)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode scalarReturn_observedPublic)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment observed)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.SHA512Blocks (read64_ofLE)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem savedBaseEq (root : CPU) :
    savedBase root = (rootFrame root).base + BitVec.ofNat 64 1840 := by
  unfold savedBase rootFrame frameBase
  change root.reg 2#5 - 112#64 = root.reg 2#5 - 1952#64 + 1840#64
  bv_omega

theorem readSaved {base root scope} (layout : RootLayout base root scope) (s t : CPU)
    (same : ∀ p, (regionSlice (rootFrame root) 1840 104).Contains p → t.mem.read8 p = s.mem.read8 p)
    (i : Fin 13) :
    t.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) := by
  have valid : (regionSlice (rootFrame root) 1840 104).Valid :=
    regionSlice_valid _ _ _ layout.wrapper.stack.ram.noWrap (by change _ ≤ 1952; decide)
  have byte (j : Nat) (size : j < 8) :
      t.mem.read8 (savedBase root + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
        s.mem.read8 (savedBase root + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    apply same
    have fit : 8 * i.val + j < (regionSlice (rootFrame root) 1840 104).bytes := by
      change 8 * i.val + j < 104
      have := i.isLt
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, savedBaseEq]
    exact caller_region_contains_offset (regionSlice (rootFrame root) 1840 104) valid _ fit
  rw [← read64_ofLE, ← read64_ofLE]
  congr 2
  apply Vector.ext
  intro j fit
  simp only [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn]
  rw [byte j fit]

theorem savedAfterEntry {base root scope out} (layout : RootLayout base root scope)
    (memory : ∀ p, scope.protected p → out.mem.read8 p = (entered root).mem.read8 p) :
    Saved root out := by
  intro i
  have words := readSaved layout (entered root) out (fun p hit =>
    memory p (.inr (layout.expand.inside (by decide : 1840 + 104 ≤ 1952) hit))) i
  have value := caller_enter_saved root 480 i
  rw [(caller_enter_execution root 480).2.2, ← (entered_effect root).2] at value
  exact words.trans value

theorem copyTrace {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (sig : s.reg 9#5 = t.reg 9#5) :
    observePolyCode Segment.copySignature.code s = observePolyCode Segment.copySignature.code t := by
  have flow : PublicFlow [0, 2, 9] s t := by
    refine ⟨pc, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact sp
    · exact sig
  exact observed flow (by decide +kernel)

theorem restoreTrace {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observePolyCode restore s = observePolyCode restore t := by
  rw [show restore = restore.take 14 ++ [scalar .ret 2] by decide +kernel]
  exact scalarReturn_observedPublic (stackFlow pc sp) (by decide +kernel)

theorem copyRun {base root scope} {entry : Entry base root scope} {env tick prior m s}
    (pre : Progress entry env tick prior m s) (cursor : Cursor base root s 200) :
    ∃ next out, Progress entry env tick (prior ++ observePolyCode Segment.copySignature.code s) next out ∧
      out.pc = base + 226#64 ∧ out.reg 2#5 = root.reg 2#5 - 592#64 ∧ out.reg 10#5 = 0#64 ∧
      (∀ p, scope.protected p → out.mem.read8 p = (execute copyR s).mem.read8 p) := by
  have pc : s.pc = base + BitVec.ofNat 64 (byteLength Segment.copySignature.leading) := cursor.pc
  have even := stageEven entry.layout.expand.baseAligned pc (by decide)
  obtain ⟨next, out, actual, state, system, owned, outPC, regs, memory⟩ :=
    trajectory (seg := .copySignature) (entry.layout.advance pre.ran pre.owned) pc even
      (fun h => by cases h) (fun _ => cursor.stack) (fun _ => cursor.signature)
      env (tick + prior.length) m pre.board pre.state
  have copied := copiedR_effect s
  rw [copyR_decode] at outPC regs memory
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = (execute copyR s).reg r := by simp only [CPU.reg, regs]
  refine ⟨next, out, pre.append actual state system owned, outPC.trans (copied.1.trans ?_),
    (reg 2).trans (copied.2.1.trans cursor.stack), (reg 10).trans copied.2.2.2.1, memory⟩
  rw [cursor.pc, BitVec.add_assoc]
  rfl

#print axioms savedAfterEntry
#print axioms copyRun

end Crypto.Ed25519.Sign.RISCV64
