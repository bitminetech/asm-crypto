import Proofs.KzgVerifyCellKzgProofBatch.RISCVRowReport

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li lift)

inductive Counter where
  | restart (proof : Bool)
  | increment (r : Rows)

namespace Counter

def loop : Counter → Rows
  | .restart proof => if proof then .proofs else .cells
  | .increment r => r

def start : Counter → Nat
  | .restart proof => Edge.offset (.beginLoop proof)
  | .increment r => (site r).increment

def ops : Counter → List Op
  | .restart _ => reset
  | .increment r => back r

def value (k : Counter) (s : CPU) : BitVec 64 :=
  match k with
  | .restart _ => 0
  | .increment _ => s.reg 25 + 1

def out (k : Counter) (s : CPU) := execute k.ops s

structure At (c : Context) (k : Counter) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 k.start
  image : Installed c s

variable {c : Context} {s t : CPU} {k : Counter}

theorem At.effect (h : At c k s) :
    let u := k.out s
    u.pc = c.base + BitVec.ofNat 64 (site k.loop).start ∧
    Arrays.Keep s u ∧ u.mem = s.mem ∧ u.reg 25 = k.value s := by
  cases k with
  | restart proof =>
    cases proof <;> simp (config := {decide := true}) [out,ops,reset,execute,li,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance,h.pc,Arrays.Keep,value,loop,start,Edge.offset,
      site,BitVec.add_assoc]
  | increment r =>
    simp only [out,ops,advance,loop,value,h.pc,start,(site r).back]
    simp (config := {decide := true}) [Arrays.Keep,CPU.reg,CPU.put]

theorem At.path (h : At c k s) :
    Path c s (observations k.ops s) (k.out s) := by
  cases k with
  | restart p => exact Edge.replay (.beginLoop p) _ h.pc h.image ⟨rfl,trivial⟩
  | increment r => exact replay r .back _ h.pc h.image ⟨rfl,rfl,trivial⟩

theorem At.paired (h : At c k s) (g : At c k t) :
    ∃ log, Path c s log (k.out s) ∧ Path c t log (k.out t) ∧ log.length = k.ops.length := by
  have pc := h.pc.trans g.pc.symm
  have eq : observations k.ops s = observations k.ops t := by
    cases k with
    | restart _ =>
      exact congrArg (fun p => [[Access.fetch p 2]]) pc
    | increment r =>
      exact (same_trace r s t pc).2
  refine ⟨_,h.path,eq.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms At.effect
#print axioms At.paired
end Counter
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
