import Proofs.BlsAggregate.RISCVPlatform
import Proofs.BlsAggregate.RISCVCompressionWalk
import Proofs.BlsAggregate.RISCVParse
import Proofs.BlsAggregate.RISCVCompressFrame

set_option maxRecDepth 23000
set_option maxHeartbeats 3800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Compress.RISCV64 (point)
open Crypto.BlsG2Double (readPoint)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)

structure Encoding (o : CPU) (p : G2) (t : CPU) : Prop where
  entry : t.pc = Child.compress.receiver o.pc
  link : t.reg 1#5 = o.pc + 230#64
  stack : t.reg 2#5 = (layoutAt o).low
  source : t.reg 10#5 = (layoutAt o).address (side (header o).count)
  dest : t.reg 11#5 = (output o).base
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p t.mem

structure Encoded (o : CPU) (p : G2) (t : CPU) : Prop where
  pc : t.pc = o.pc + 230#64
  stack : t.reg 2#5 = (layoutAt o).low
  bytes : outputBytes t.mem (output o).base = pointToSignature p
  frame : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).workspace.Contains x →
    ¬(output o).Contains x → t.mem.cells x = (savedMemory o).cells x

variable {o s t u : CPU} {p : G2}

theorem Compressing.enter (a : Compressing o p s) : Encoding o p (compressEntry s) := by
  obtain ⟨pc,link,sp,x,dst,_,_,_,_,_,m⟩ := compress_entry o.pc s a.position.pc
  have r := a.position.regs
  refine ⟨pc,link,sp.trans r.stack,x.trans r.left,dst.trans r.destination,?_⟩
  rw [m];exact a.acc

theorem compressedPoint (s : CPU) : point s = readPoint s.mem (s.reg 10#5) := by
  let x := s.reg 10#5
  change Crypto.BlsG2Neg.Point.mk (Crypto.BlsFp6Neg.readFp2 s.mem (x + 0#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (x + 96#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (x + 192#64)).bytes = readPoint s.mem x
  rw [BitVec.add_zero]
  rfl

open Crypto.BlsG2Compress.RISCV64 (Caller clip Native StrongResult scope)
open Crypto.BlsG2Uncompress.RISCV64 (Walk)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64 restricted_read8)

theorem Encoding.finish (v : Placed o) {base : Addr} {a : Caller base} {e : List (List Crypto.RISCV64.Access)}
    (r : Encoding o p a.cpu) (path : Native (clip a) (clip a).cpu e u) (z : StrongResult (clip a) u) :
    ∃ x, Run a.cpu e x ∧ Encoded o p x := by
  obtain ⟨x,run,seen,frame⟩ := restore_walk (compress_walk path) (sc := scope base a.cpu) (full := a.cpu) rfl
  rw [seen] at z
  refine ⟨x,⟨run,z.fixed⟩,⟨z.pc.trans r.link,z.stack.trans r.stack,?_,?_⟩⟩
  · have val := z.bytes
    let sc := scope base a.cpu
    change outputBytes (view sc x).mem (a.cpu.reg 11#5) =
      BlsG2Compress.reference (point (view sc a.cpu)) at val
    have src : (view sc a.cpu).reg 10#5 = (layoutAt o).address (side (header o).count) := r.source
    rw [r.dest,compressedPoint,src] at val
    refine Eq.trans ?_ r.acc.signature
    simpa only [outputBytes,readPoint,Crypto.BlsFp6Neg.readFp2,Crypto.BlsFpNeg.ARM64.readWords,
      view_mem,restricted_read64,restricted_read8] using val
  · intro y off away out
    refine Eq.trans (frame y ?_) (r.acc.stable y off away)
    rintro (hit|hit)
    · apply out
      unfold BlsG2Compress.RISCV64.output at hit
      rw [r.dest] at hit
      exact hit
    · unfold BlsG2Compress.RISCV64.frame at hit
      rw [r.stack] at hit
      exact off (v.good.localStack 1968 (by change 1968 ≤ 2624;decide) y hit)

theorem compress_children {a b : Caller (Child.compress.receiver o.pc)} {other : CPU}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.reg 2#5 = other.reg 2#5) (layout : header o = header other)
    (dest : (output o).base = (output other).base)
    (l : Encoding o p a.cpu) (r : Encoding other p b.cpu) :
    ∃ x y e, e.length ≤ BlsG2Compress.RISCV64.instructionBound ∧
      Run a.cpu e x ∧ Run b.cpu e y ∧ Encoded o p x ∧ Encoded other p y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Compress.RISCV64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.stack,r.stack,eq]
    · change a.cpu.reg 10#5 = b.cpu.reg 10#5
      rw [l.source,r.source,eq,layout]
    · exact l.dest.trans (dest.trans r.dest.symm)
    · exact l.link.trans ((congrArg (fun base => base + 230#64) same).trans r.link.symm)
  obtain ⟨x,y,e,k,ax,by',hx,hy⟩ := BlsG2Compress.RISCV64.pair_with_frame (clip a) (clip b)
    ⟨pub.stack,pub.input,pub.output,pub.returnAddress⟩
  obtain ⟨u,lu,hu⟩ := l.finish v (a := a) ax hx
  obtain ⟨t,rt,ht⟩ := r.finish w (a := b) by' hy
  exact ⟨u,t,e,k,lu,rt,hu,ht⟩

#print axioms Compressing.enter
#print axioms compressedPoint
#print axioms Encoding.finish
#print axioms compress_children

end Crypto.BlsAggregate.RISCV64
