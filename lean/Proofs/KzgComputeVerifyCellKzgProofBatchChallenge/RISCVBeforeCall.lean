import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoopPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)


variable {s u : CPU} {b : Buffers} {q : Request} {base : BitVec 64}

def AtCall (base : BitVec 64) (site : CallSite) (s : CPU) :=
  s.pc = base + BitVec.ofNat 64 site.offset

theorem AtHead.commit_call {i : Fin q.m} (h : AtHead s b q .commit i.val)
    (pos : Located base .commitBound s) :
    let u := compareCount s .commit
    let w := run commitArgs u
    Path base s [(.commitBound,s),(.commitArgs,u)] w ∧ AtCall base .validate w ∧
    Compared s u b q .commit i.val ∧
    PointSetup u w b b.commitments i.val 32 (b.insert q.m i.val u.mem) ∧
    Working w b q (i.val+1) ∧ cursor w .commit = BitVec.ofNat 64 i.val := by
  let u := compareCount s .commit
  let w := run commitArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos
  have here : Located base .commitArgs u := atArgs
  have step : Path base u [(.commitArgs,u)] w := Walk.one here
  have args := c.commit_args (i := i)
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.pc = u.pc + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.indices_call (h : AtHead s b q .index q.n)
    (pos : Located base .indexBound s) :
    let u := compareCount s .index
    let w := run indicesArgs u
    Path base s [(.indexBound,s),(.indicesArgs,u)] w ∧ AtCall base .indices w ∧
    Compared s u b q .index q.n ∧
    CallSetup u w 6 b.cellIndices.data (b.request.base + 16#64) ∧
    Working w b q q.m := by
  let u := compareCount s .index
  let w := run indicesArgs u
  obtain ⟨path,work,atArgs,_⟩ := h.exit pos
  have c := h.compare
  have here : Located base .indicesArgs u := atArgs
  have step : Path base u [(.indicesArgs,u)] w := Walk.one here
  have args := c.indices_args
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.pc = u.pc + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.proof_call {i : Fin q.n} (h : AtHead s b q .proof i.val)
    (pos : Located base .proofBound s) :
    let u := compareCount s .proof
    let w := run proofArgs u
    Path base s [(.proofBound,s),(.proofArgs,u)] w ∧ AtCall base .proof w ∧
    Compared s u b q .proof i.val ∧
    PointSetup u w b b.proofs i.val 14 u.mem ∧
    Working w b q q.m ∧ cursor w .proof = BitVec.ofNat 64 i.val := by
  let u := compareCount s .proof
  let w := run proofArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos
  have here : Located base .proofArgs u := atArgs
  have step : Path base u [(.proofArgs,u)] w := Walk.one here
  have args := c.proof_args (i := i)
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.pc = u.pc + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.parse_call {i : Fin q.n} (h : AtHead s b q .cell i.val)
    (pos : Located base .cellBound s) :
    let u := compareCount s .cell
    let w := run parseArgs u
    Path base s [(.cellBound,s),(.parseArgs,u)] w ∧ AtCall base .parse w ∧
    Compared s u b q .cell i.val ∧
    CallSetup u w 18 (b.cells.item 2048 i.val).base
      (base + BitVec.ofInt 64 riscvCountDelta) ∧
    w.reg 12#5 = b.values.base ∧
    Working w b q q.m ∧ cursor w .cell = BitVec.ofNat 64 i.val := by
  let u := compareCount s .cell
  let w := run parseArgs u
  obtain ⟨path,c,atArgs⟩ := h.item i.isLt pos
  have here : Located base .parseArgs u := atArgs
  have step : Path base u [(.parseArgs,u)] w := Walk.one here
  have args := c.parse_args (i := i) (base := base) here
  have jump := args.1.pc
  refine ⟨path.append step,?_,c,args⟩
  unfold Located at here
  unfold AtCall
  change w.pc = u.pc + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem AtHead.hash_call (h : AtHead s b q .cell q.n)
    (pos : Located base .cellBound s) :
    let u := compareCount s .cell
    let w := run hashArgs u
    Path base s [(.cellBound,s),(.hashArgs,u)] w ∧ AtCall base .hash w ∧
    Compared s u b q .cell q.n ∧
    w.reg 2 = u.reg 2 ∧
    b.HashCall q u.mem w.mem (w.reg 10) (w.reg 11) (w.reg 12) := by
  let u := compareCount s .cell
  let w := run hashArgs u
  obtain ⟨path,work,atArgs,_⟩ := h.exit pos
  have c := h.compare
  have here : Located base .hashArgs u := atArgs
  have step : Path base u [(.hashArgs,u)] w := Walk.one here
  obtain ⟨jump,stats⟩ := hash_arguments u b q work.table.complete work.dest work.m
  refine ⟨path.append step,?_,c,stats⟩
  unfold Located at here
  unfold AtCall
  change w.pc = u.pc + _ at jump
  rw [jump,here,BitVec.add_assoc]
  rfl

theorem encode_call (pos : Located base .encodeArgs s)
    (place : s.reg 22#5 = b.request.base)
    (ptr : s.reg 23#5 = b.challenge) :
    let w := run encodeArgs s
    Path base s [(.encodeArgs,s)] w ∧ AtCall base .encode w ∧
    CallSetup s w 6 b.field.base b.challenge := by
  have args := encodeArgs_effect s b place ptr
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
