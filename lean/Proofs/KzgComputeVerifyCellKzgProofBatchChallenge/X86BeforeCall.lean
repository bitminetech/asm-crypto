import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


variable {s u : Cpu} {b : Buffers} {q : Request} {base : BitVec 64}

def AtCall (base : BitVec 64) (site : CallSite) (s : Cpu) :=
  s.rip = base + BitVec.ofNat 64 site.offset

theorem AtHead.commit_call {i : Fin q.m} (h : AtHead s b q .commit i.val)
    (pos : Located base .commitBound s)
    (valid : BranchTargets base) :
    let u := compareCount s .commit
    let w := execute commitArgs u
    Path base s [(.commitBound,s),(.commitArgs,u)] w ∧ AtCall base .validate w ∧
    Compared s u b q .commit i.val ∧
    PointSetup u w b b.commitments i.val 19 (b.insert q.m i.val (byteView u.mem)) ∧
    Working w b q (i.val+1) ∧ cursor w .commit = BitVec.ofNat 64 i.val := by
  let u := compareCount s .commit
  let w := execute commitArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos valid
  have here : Located base .commitArgs u := atArgs
  have step : Path base u [(.commitArgs,u)] w := Walk.one here
  have args := c.commit_args (i := i)
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.rip = u.rip + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.indices_call (h : AtHead s b q .index q.n)
    (pos : Located base .indexBound s)
    (valid : BranchTargets base) :
    let u := compareCount s .index
    let w := execute indicesArgs u
    Path base s [(.indexBound,s),(.indicesArgs,u)] w ∧ AtCall base .indices w ∧
    Compared s u b q .index q.n ∧
    CallSetup u w 8 b.cellIndices.data (u.regs.get .rsp + 8#64) ∧
    Working w b q q.m := by
  let u := compareCount s .index
  let w := execute indicesArgs u
  obtain ⟨path,work,atArgs,_⟩ := h.exit pos valid
  have c := h.compare (compare_target valid pos)
  have here : Located base .indicesArgs u := atArgs
  have step : Path base u [(.indicesArgs,u)] w := Walk.one here
  have args := c.indices_args
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.rip = u.rip + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.proof_call {i : Fin q.n} (h : AtHead s b q .proof i.val)
    (pos : Located base .proofBound s)
    (valid : BranchTargets base) :
    let u := compareCount s .proof
    let w := execute proofArgs u
    Path base s [(.proofBound,s),(.proofArgs,u)] w ∧ AtCall base .proof w ∧
    Compared s u b q .proof i.val ∧
    PointSetup u w b b.proofs i.val 11 (byteView u.mem) ∧
    Working w b q q.m ∧ cursor w .proof = BitVec.ofNat 64 i.val := by
  let u := compareCount s .proof
  let w := execute proofArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos valid
  have here : Located base .proofArgs u := atArgs
  have step : Path base u [(.proofArgs,u)] w := Walk.one here
  have args := c.proof_args (i := i)
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.rip = u.rip + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.parse_call {i : Fin q.n} (h : AtHead s b q .cell i.val)
    (pos : Located base .cellBound s)
    (valid : BranchTargets base) :
    let u := compareCount s .cell
    let w := execute parseArgs u
    Path base s [(.cellBound,s),(.parseArgs,u)] w ∧ AtCall base .parse w ∧
    Compared s u b q .cell i.val ∧
    CallSetup u w 24 (b.cells.item 2048 i.val).base
      (base + BitVec.ofInt 64 x86CountDelta) ∧
    w.regs.get .rdx = b.values.base ∧
    Working w b q q.m ∧ cursor w .cell = BitVec.ofNat 64 i.val := by
  let u := compareCount s .cell
  let w := execute parseArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos valid
  have here : Located base .parseArgs u := atArgs
  have step : Path base u [(.parseArgs,u)] w := Walk.one here
  have args := c.parse_args (i := i) (base := base) here
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.rip = u.rip + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.hash_call (h : AtHead s b q .cell q.n)
    (pos : Located base .cellBound s)
    (valid : BranchTargets base) :
    let u := compareCount s .cell
    let w := execute hashArgs u
    Path base s [(.cellBound,s),(.hashArgs,u)] w ∧ AtCall base .hash w ∧
    Compared s u b q .cell q.n ∧
    w.regs.get .rsp = u.regs.get .rsp ∧ w.ms = none ∧
    b.HashCall q (byteView u.mem) (byteView w.mem) (w.regs.get .rdi) (w.regs.get .rsi) (w.regs.get .rdx) := by
  let u := compareCount s .cell
  let w := execute hashArgs u
  obtain ⟨path,work,atArgs,_⟩ := h.exit pos valid
  have c := h.compare (compare_target valid pos)
  have here : Located base .hashArgs u := atArgs
  have step : Path base u [(.hashArgs,u)] w := Walk.one here
  obtain ⟨jump,stats⟩ := hash_arguments u b q work.live work.dest work.m c.index
  refine ⟨path.append step,?_,c,stats⟩
  unfold Located at here
  unfold AtCall
  change w.rip = u.rip + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem encode_call (pos : Located base .encodeArgs s) (live : s.ms = none)
    (place : s.regs.get .r15 = b.request.base)
    (ptr : s.mem.readSize .q (s.regs.get .rsp + 80#64) = b.challenge) :
    let w := execute encodeArgs s
    Path base s [(.encodeArgs,s)] w ∧ AtCall base .encode w ∧
    CallSetup s w 9 b.field.base b.challenge := by
  have args := encodeArgs_effect s b live place ptr
  refine ⟨Walk.one pos,?_,args⟩
  unfold Located at pos
  unfold AtCall
  rw [args.pc,pos,BitVec.add_assoc]
  rfl

#print axioms AtHead.commit_call
#print axioms AtHead.indices_call
#print axioms AtHead.proof_call
#print axioms AtHead.parse_call
#print axioms AtHead.hash_call
#print axioms encode_call
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
