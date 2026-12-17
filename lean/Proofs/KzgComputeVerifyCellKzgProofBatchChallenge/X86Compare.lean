import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LoopHead
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

variable {s u : Cpu} {b : Buffers} {q : Request} {p : Phase} {i k : Nat}

def testOffset : Phase → BitVec 64
  | .commit => 202#64
  | .index => 256#64
  | .proof => 315#64
  | .cell => 369#64

def passBytes : Phase → BitVec 64
  | .commit => 11#64
  | .index => 7#64
  | .proof => 12#64
  | .cell => 12#64

def exitBytes : Phase → BitVec 64
  | .commit => 52#64
  | .index => 28#64
  | .proof => 45#64
  | .cell => 54#64

def compareCount (s : Cpu) : Phase → Cpu
  | .commit => execute (commitTest ++ commitExit) s
  | .index => execute (indexTest ++ indexExit) s
  | .proof => execute (proofTest ++ proofExit) s
  | .cell => execute (cellTest ++ cellExit) s

structure Compared (s u : Cpu) (b : Buffers) (q : Request) (p : Phase) (i : Nat) : Prop where
  head : AtHead u b q p i
  stable : Unchanged s u
  pc : u.rip = s.rip + if i < p.count q then passBytes p else exitBytes p
  index : u.regs.get .rax = BitVec.ofNat 64 i

def loadCursor (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + 16#64))
          rip := s.rip + 5#64}

theorem cursor_load (s : Cpu) (live : s.ms = none) :
    execute [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)),5⟩] s = loadCursor s := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp [loadCursor,Value.writeView_q,fromReg,Ea.addr,Ea.offset]

theorem AtHead.checked (h : AtHead s b q p i) (u : Cpu)
    (mem : u.mem = s.mem) (live : u.ms = none) (stack : u.regs.get .rsp = s.regs.get .rsp)
    (same : ∀ r, r ≠ .rax → u.regs.get r = s.regs.get r)
    (rax : u.regs.get .rax = BitVec.ofNat 64 i)
    (pc : u.rip = s.rip + if i < p.count q then passBytes p else exitBytes p) :
    Compared s u b q p i := by
  have d := h.data
  have localsEq : locals u = locals s := by unfold locals;rw [stack]
  have frame : LocalFrame u b := by
    constructor <;> rw [localsEq]
    · exact d.frame.valid
    · exact d.frame.apart
    · exact d.frame.inputs
  refine ⟨⟨⟨d.ready,by rw [mem];exact d.payload,by rw [mem];exact d.table,
    (same _ (by decide)).trans d.commitments,(same _ (by decide)).trans d.commitmentIndices,
    (same _ (by decide)).trans d.cellIndices,(same _ (by decide)).trans d.cells,
    (same _ (by decide)).trans d.proofs,(same _ (by decide)).trans d.dest,
    by rw [stack,mem,d.m],by rw [stack,mem,d.n],live,frame⟩,?_,h.bound⟩,⟨mem,stack,live⟩,pc,rax⟩
  have pos := h.position
  cases p <;> simp only [cursor,mem,stack,rax] at pos ⊢
  all_goals exact pos

theorem compare_commit (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 52#64) = true) :
    compareCount s .commit =
      boundState (loadCursor s) ((loadCursor s).regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsp)) 6#64 47#64 := by
  have splitCode : commitTest = [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)),5⟩] ++ commitTest.drop 1 := by
    rw [commitTest_bytes]
    rfl
  rw [compareCount,splitCode,List.append_assoc,Crypto.Poly1305.X86_64.execute_append,cursor_load s live]
  exact commitExit_effect (loadCursor s) live (by simpa only [loadCursor,BitVec.add_assoc] using target)

theorem compare_proof (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 45#64) = true) :
    compareCount s .proof =
      boundState (loadCursor s) ((loadCursor s).regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 7#64 40#64 := by
  have splitCode : proofTest = [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)),5⟩] ++ proofTest.drop 1 := by
    rw [proofTest_bytes]
    rfl
  rw [compareCount,splitCode,List.append_assoc,Crypto.Poly1305.X86_64.execute_append,cursor_load s live]
  exact proofExit_effect (loadCursor s) live (by simpa only [loadCursor,BitVec.add_assoc] using target)

theorem compare_cell (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 54#64) = true) :
    compareCount s .cell =
      boundState (loadCursor s) ((loadCursor s).regs.get .rax)
        (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 7#64 49#64 := by
  have splitCode : cellTest = [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 16#64)),5⟩] ++ cellTest.drop 1 := by
    rw [cellTest_bytes]
    rfl
  rw [compareCount,splitCode,List.append_assoc,Crypto.Poly1305.X86_64.execute_append,cursor_load s live]
  exact cellExit_effect (loadCursor s) live (by simpa only [loadCursor,BitVec.add_assoc] using target)

theorem AtHead.compare (h : AtHead s b q p i)
    (target : canonical (s.rip + exitBytes p) = true) :
    Compared s (compareCount s p) b q p i := by
  have pos := h.position
  have bound := p.test h.data.ready.toValid h.bound
  have d := h.data
  cases p
  · rw [compare_commit s d.live target]
    simp only [Phase.count] at bound
    simp only [cursor] at pos
    refine h.checked _ rfl d.live rfl ?_ (by exact pos) ?_
    · intro r hr;exact Regs.get_set_ne _ _ _ _ (Ne.symm hr)
    · simp only [boundState,loadCursor,Regs.get_set_same,pos,d.m,bound,Phase.count,passBytes,exitBytes,BitVec.add_assoc]
      split <;> rfl
  · rw [compareCount,indexExit_effect s d.live target]
    simp only [Phase.count] at bound
    simp only [cursor] at pos
    refine h.checked _ rfl d.live rfl ?_ pos ?_
    · exact fun _ _ => rfl
    · simp only [boundState,pos,d.n,bound,Phase.count,passBytes,exitBytes]

  · rw [compare_proof s d.live target]
    simp only [Phase.count] at bound
    simp only [cursor] at pos
    refine h.checked _ rfl d.live rfl ?_ (by exact pos) ?_
    · intro r hr;exact Regs.get_set_ne _ _ _ _ (Ne.symm hr)
    · simp only [boundState,loadCursor,Regs.get_set_same,pos,d.n,bound,Phase.count,passBytes,exitBytes,BitVec.add_assoc]
      split <;> rfl
  · rw [compare_cell s d.live target]
    simp only [Phase.count] at bound
    simp only [cursor] at pos
    refine h.checked _ rfl d.live rfl ?_ (by exact pos) ?_
    · intro r hr;exact Regs.get_set_ne _ _ _ _ (Ne.symm hr)
    · simp only [boundState,loadCursor,Regs.get_set_same,pos,d.n,bound,Phase.count,passBytes,exitBytes,BitVec.add_assoc]
      split <;> rfl

#print axioms AtHead.compare
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
