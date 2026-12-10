import Proofs.BlsG1Mul.RISCVStandardLatchPair
import Proofs.BlsG1Mul.RISCVStandardPointerInputs

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.BlsG1Double (coordinates pointValue)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure LoopReady (entry s t : CPU) (p : G1 Fp) (k : Nat) : Prop where
  rights : WorkspaceRights t
  code : CodeState entry t
  selection : SelectionResources t
  literal : LiteralResources t
  aligned : (t.reg 2#5).toNat % 16 = 0
  original : pointValue t.mem (t.reg 20#5) = coordinates p
  scalar : (readLimbs t.mem (t.reg 18#5)).value = k

theorem loop_ready (entry s t : CPU) {p : G1 Fp} {k : Nat} {events}
    (path : Replay (imagesAt entry) s events t) (ptr : LoopPointers s t)
    (frame : ∀ addr, ¬(activeStack s).Contains addr → t.mem.cells addr = s.mem.cells addr)
    (rights : WorkspaceRights s) (code : CodeState entry s) (selection : SelectionResources s)
    (literal : LiteralResources s) (aligned : (s.reg 2#5).toNat % 16 = 0)
    (original : pointValue s.mem (s.reg 20#5) = coordinates p)
    (scalar : (readLimbs s.mem (s.reg 18#5)).value = k) : LoopReady entry s t p k := by
  have inp := selection_pointer_inputs s t ptr.point ptr.scalar selection frame
  exact ⟨workspace_rights_preserved entry s t path rights ptr.stack,
    code_state_preserved entry s t path ptr.stack frame code,
    selection_pointers_preserved entry s t path ptr.stack ptr.scalar ptr.point selection,
    literal_pointers_preserved entry s t path ptr.stack ptr.literal frame literal,
    by rw [ptr.stack]; exact aligned, inp.1.trans original, by rw [inp.2]; exact scalar⟩

theorem loop_run_pair (n : Nat) (bound : n < 256) (entry a b : CPU)
    {p q x y : G1 Fp} {k l : Nat}
    (pca : a.pc = entry.pc + 78#64) (pcb : b.pc = entry.pc + 78#64)
    (ia : a.reg 19#5 = BitVec.ofNat 64 n) (ib : b.reg 19#5 = BitVec.ofNat 64 n)
    (wa : WorkspaceRights a) (wb : WorkspaceRights b)
    (spa : (a.reg 2#5).toNat % 16 = 0) (spb : (b.reg 2#5).toNat % 16 = 0)
    (ca : CodeState entry a) (cb : CodeState entry b)
    (ra : SelectionResources a) (rb : SelectionResources b)
    (la : LiteralResources a) (lb : LiteralResources b)
    (pa : pointValue a.mem (a.reg 20#5) = coordinates p)
    (pb : pointValue b.mem (b.reg 20#5) = coordinates q)
    (xa : pointValue a.mem (a.reg 2#5) = coordinates x)
    (yb : pointValue b.mem (b.reg 2#5) = coordinates y)
    (ka : (readLimbs a.mem (a.reg 18#5)).value = k)
    (kb : (readLimbs b.mem (b.reg 18#5)).value = l)
    (sameSP : a.reg 2#5 = b.reg 2#5)
    (sameScalar : a.reg 18#5 = b.reg 18#5)
    (samePoint : a.reg 20#5 = b.reg 20#5)
    (sameLiteral : a.reg 21#5 = b.reg 21#5) :
    ∃ outA outB events, Replay (imagesAt entry) a events outA ∧ Replay (imagesAt entry) b events outB ∧
      outA.pc = entry.pc + 194#64 ∧ outB.pc = entry.pc + 194#64 ∧
      LoopPointers a outA ∧ LoopPointers b outB ∧
      pointValue outA.mem (outA.reg 2#5) = coordinates (Crypto.BlsG1Mul.run k p (n+1) x) ∧
      pointValue outB.mem (outB.reg 2#5) = coordinates (Crypto.BlsG1Mul.run l q (n+1) y) ∧
      (∀ addr, ¬(activeStack a).Contains addr → outA.mem.cells addr = a.mem.cells addr) ∧
      (∀ addr, ¬(activeStack b).Contains addr → outB.mem.cells addr = b.mem.cells addr) ∧
      events.length = (n+1) * roundCount := by
  induction n generalizing a b x y with
  | zero =>
    let i : Fin 256 := ⟨0, by decide⟩
    obtain ⟨outA,outB,events,pathA,pathB,pcA,pcB,idxA,idxB,ptrA,ptrB,valA,valB,frameA,frameB,len⟩ :=
      round_step_pair entry a b i pca pcb ia ib wa wb spa spb ca cb ra rb la lb pa pb xa yb sameSP sameScalar samePoint sameLiteral
    refine ⟨outA,outB,events,pathA,pathB,?_,?_,ptrA,ptrB,?_,?_,frameA,frameB,by simpa only [Nat.zero_add, Nat.one_mul] using len⟩
    · simpa [i] using pcA
    · simpa [i] using pcB
    · simpa [Crypto.BlsG1Mul.run, i, ka] using valA
    · simpa [Crypto.BlsG1Mul.run, i, kb] using valB
  | succ n ih =>
    let i : Fin 256 := ⟨n+1, bound⟩
    obtain ⟨ma,mb,ev,pathA,pathB,pcA,pcB,idxA,idxB,ptrA,ptrB,valA,valB,frameA,frameB,lenFirst⟩ :=
      round_step_pair entry a b i pca pcb ia ib wa wb spa spb ca cb ra rb la lb pa pb xa yb sameSP sameScalar samePoint sameLiteral
    have readyA := loop_ready entry a ma pathA ptrA frameA wa ca ra la spa pa ka
    have readyB := loop_ready entry b mb pathB ptrB frameB wb cb rb lb spb pb kb
    have pcMA : ma.pc = entry.pc + 78#64 := by simpa [i] using pcA
    have pcMB : mb.pc = entry.pc + 78#64 := by simpa [i] using pcB
    have countA : ma.reg 19#5 = BitVec.ofNat 64 n := by
      rw [idxA]
      dsimp [i]
      have : n < 256 := by omega
      bv_omega
    have countB : mb.reg 19#5 = BitVec.ofNat 64 n := by
      rw [idxB]
      dsimp [i]
      have : n < 256 := by omega
      bv_omega
    have valueA : pointValue ma.mem (ma.reg 2#5) = coordinates (Crypto.BlsG1Mul.round k (n+1) p x) := by simpa [i, ka] using valA
    have valueB : pointValue mb.mem (mb.reg 2#5) = coordinates (Crypto.BlsG1Mul.round l (n+1) q y) := by simpa [i, kb] using valB
    have spMid := ptrA.stack.trans (sameSP.trans ptrB.stack.symm)
    have scalarMid := ptrA.scalar.trans (sameScalar.trans ptrB.scalar.symm)
    have pointMid := ptrA.point.trans (samePoint.trans ptrB.point.symm)
    have litMid := ptrA.literal.trans (sameLiteral.trans ptrB.literal.symm)
    obtain ⟨outA,outB,tail,tailA,tailB,pcTailA,pcTailB,ptrTailA,ptrTailB,valTailA,valTailB,frameTailA,frameTailB,lenTail⟩ :=
      ih (by omega) ma mb pcMA pcMB countA countB readyA.rights readyB.rights readyA.aligned readyB.aligned
        readyA.code readyB.code readyA.selection readyB.selection readyA.literal readyB.literal readyA.original readyB.original
        valueA valueB readyA.scalar readyB.scalar spMid scalarMid pointMid litMid
    have ptrOutA : LoopPointers a outA :=
      ⟨ptrTailA.stack.trans ptrA.stack, ptrTailA.result.trans ptrA.result, ptrTailA.scalar.trans ptrA.scalar,
        ptrTailA.point.trans ptrA.point, ptrTailA.literal.trans ptrA.literal⟩
    have ptrOutB : LoopPointers b outB :=
      ⟨ptrTailB.stack.trans ptrB.stack, ptrTailB.result.trans ptrB.result, ptrTailB.scalar.trans ptrB.scalar,
        ptrTailB.point.trans ptrB.point, ptrTailB.literal.trans ptrB.literal⟩
    have outsideA (addr) (away : ¬(activeStack a).Contains addr) : outA.mem.cells addr = a.mem.cells addr := by
      have region : activeStack ma = activeStack a := by unfold activeStack; rw [ptrA.stack]
      exact (frameTailA addr (by rwa [region])).trans (frameA addr away)
    have outsideB (addr) (away : ¬(activeStack b).Contains addr) : outB.mem.cells addr = b.mem.cells addr := by
      have region : activeStack mb = activeStack b := by unfold activeStack; rw [ptrB.stack]
      exact (frameTailB addr (by rwa [region])).trans (frameB addr away)
    refine ⟨outA,outB,ev ++ tail,pathA.append tailA,pathB.append tailB,pcTailA,pcTailB,ptrOutA,ptrOutB,?_,?_,outsideA,outsideB,?_⟩
    · simpa [Crypto.BlsG1Mul.run] using valTailA
    · simpa [Crypto.BlsG1Mul.run] using valTailB
    · simp only [List.length_append, lenFirst, lenTail, Nat.add_mul, Nat.one_mul]
      omega

#print axioms loop_run_pair
end Crypto.BlsG1Mul.Standard.RISCV64
