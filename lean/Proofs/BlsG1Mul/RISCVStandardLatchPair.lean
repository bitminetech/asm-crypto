import Proofs.BlsG1Mul.RISCVStandardRoundPair
import Proofs.BlsG1Mul.RISCVStandardRoundStep

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure LatchReady (entry s : CPU) (i : Fin 256) : Prop where
  path : Replay (imagesAt entry) s (observations latch s) (execute latch s)
  pc : (execute latch s).pc = (if 0 < i.val then entry.pc + 78#64 else entry.pc + 194#64)
  index : (execute latch s).reg 19#5 = BitVec.ofNat 64 i.val - 1#64
  pointers : LoopPointers s (execute latch s)
  mem : (execute latch s).mem = s.mem

theorem latch_ready (entry s : CPU) (i : Fin 256)
    (pc : s.pc = entry.pc + 188#64) (idx : s.reg 19#5 = BitVec.ofNat 64 i.val)
    (code : CodeState entry s) : LatchReady entry s i := by
  have effect := latch_effect s i idx
  have executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s := by
    refine ⟨code.grants.even .main, ?_⟩
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j hj
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp (code.grants.executable .main) j (by omega)
  refine ⟨latch_replay entry s code.loaded executable pc, ?_, ?_, ?_, effect.2.2.1⟩
  · rw [effect.1, pc]; split <;> bv_omega
  · rw [effect.2.1, idx]
  · exact ⟨effect.2.2.2 2#5 (by decide), effect.2.2.2 9#5 (by decide),
      effect.2.2.2 18#5 (by decide), effect.2.2.2 20#5 (by decide),
      effect.2.2.2 21#5 (by decide)⟩

theorem round_step_pair (entry a b : CPU) {p q x y : G1 Fp} (i : Fin 256)
    (pca : a.pc = entry.pc + 78#64) (pcb : b.pc = entry.pc + 78#64)
    (ia : a.reg 19#5 = BitVec.ofNat 64 i.val) (ib : b.reg 19#5 = BitVec.ofNat 64 i.val)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (xa : pointValue a.mem (a.reg 2#5) = coordinates x)
    (yb : pointValue b.mem (b.reg 2#5) = coordinates y)
    (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameScalar : a.reg 18#5 = b.reg 18#5)
    (samePoint : a.reg 20#5 = b.reg 20#5)
    (sameLiteral : a.reg 21#5 = b.reg 21#5) :
    ∃ outA outB events, Replay (imagesAt entry) a events outA ∧ Replay (imagesAt entry) b events outB ∧
      outA.pc = (if 0 < i.val then entry.pc + 78#64 else entry.pc + 194#64) ∧
      outB.pc = (if 0 < i.val then entry.pc + 78#64 else entry.pc + 194#64) ∧
      outA.reg 19#5 = BitVec.ofNat 64 i.val - 1#64 ∧ outB.reg 19#5 = BitVec.ofNat 64 i.val - 1#64 ∧
      LoopPointers a outA ∧ LoopPointers b outB ∧
      pointValue outA.mem (outA.reg 2#5) = coordinates (Crypto.BlsG1Mul.round (readLimbs a.mem (a.reg 18#5)).value i.val p x) ∧
      pointValue outB.mem (outB.reg 2#5) = coordinates (Crypto.BlsG1Mul.round (readLimbs b.mem (b.reg 18#5)).value i.val q y) ∧
      (∀ addr, ¬(activeStack a).Contains addr → outA.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → outB.mem.cells addr = b.mem.cells addr) ∧
      events.length = roundCount := by
  obtain ⟨ma,mb,ev,pathA,pathB,pcA,pcB,regsA,regsB,valA,valB,frameA,frameB,len⟩ :=
    round_body_pair entry a b i pca pcb ia ib wa wb spa spb ca cb ra rb la lb pa pb xa yb sameSP sameScalar samePoint sameLiteral
  have codeA := code_state_preserved entry a ma pathA regsA.stack frameA ca
  have codeB := code_state_preserved entry b mb pathB regsB.stack frameB cb
  have readyA := latch_ready entry ma i pcA (regsA.index.trans ia) codeA
  have readyB := latch_ready entry mb i pcB (regsB.index.trans ib) codeB
  have traceEq := latch_public ma mb (pcA.trans pcB.symm)
  have ptrA : LoopPointers a (execute latch ma) :=
    ⟨readyA.pointers.stack.trans regsA.stack, readyA.pointers.result.trans regsA.result,
      readyA.pointers.scalar.trans regsA.scalar, readyA.pointers.point.trans regsA.point,
      readyA.pointers.literal.trans regsA.literal⟩
  have ptrB : LoopPointers b (execute latch mb) :=
    ⟨readyB.pointers.stack.trans regsB.stack, readyB.pointers.result.trans regsB.result,
      readyB.pointers.scalar.trans regsB.scalar, readyB.pointers.point.trans regsB.point,
      readyB.pointers.literal.trans regsB.literal⟩
  refine ⟨execute latch ma,execute latch mb,ev ++ observations latch ma,pathA.append readyA.path,?_,
    readyA.pc,readyB.pc,readyA.index,readyB.index,ptrA,ptrB,?_,?_,?_,?_,?_⟩
  · rw [traceEq]; exact pathB.append readyB.path
  · rw [readyA.mem, readyA.pointers.stack]; exact valA
  · rw [readyB.mem, readyB.pointers.stack]; exact valB
  · intro addr away; rw [readyA.mem]; exact frameA addr away
  · intro addr away; rw [readyB.mem]; exact frameB addr away
  · simp only [roundCount, List.length_append, observations_count, len]

#print axioms round_step_pair
end Crypto.BlsG1Mul.Standard.RISCV64
