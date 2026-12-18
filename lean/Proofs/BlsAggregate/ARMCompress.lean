import Proofs.BlsAggregate.ARMRound
import Proofs.BlsAggregate.ARMLaunch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Compress.ARMClip

set_option maxRecDepth 23000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Compress.ARM64 (Caller clip scope point_view SerialResult completed_pair point input frame)
open Crypto.BlsG2Double (readPoint)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)

structure Encoding (o : State) (p : G2) (t : State) : Prop where
  entry : t.pc = compressBase o.pc
  link : t.readReg64 .lr = o.pc + 256#64
  stack : t.sp = (layoutAt o).low
  live : t.status = .Running
  source : t.readReg64 .x0 = (layoutAt o).address (side (header o).count)
  dest : BlsG2Compress.ARM64.output t = output o
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p t.mem

structure Encoded (o : State) (p : G2) (t : State) : Prop where
  pc : t.pc = o.pc + 256#64
  stack : t.sp = (layoutAt o).low
  live : t.status = .Running
  bytes : outputBytes t.mem (output o).base = pointToSignature p
  frame : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).workspace.Contains x →
    ¬(output o).Contains x → t.mem.cells x = (savedMemory o).cells x

variable {o s t u : State} {p : G2}

theorem Compressing.enter (a : Compressing o p s) : Encoding o p (compressEntry s) := by
  obtain ⟨pc,link,sp,x,dst,_,_,_,_,_,m,l⟩ := compress_entry o.pc s a.position.pc
  have r := a.position.regs
  refine ⟨pc,link,sp.trans r.stack,l.trans a.position.live,x.trans r.left,?_,?_⟩
  · rw [BlsG2Compress.ARM64.output,dst,r.destination]
    rfl
  · rw [m]; exact a.acc

theorem compressedPoint (s : State) : point s = readPoint s.mem (s.readReg64 .x0) := by
  let x := s.readReg64 .x0
  change Crypto.BlsG2Neg.Point.mk (Crypto.BlsFp6Neg.readFp2 s.mem (x + 0#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (x + 96#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (x + 192#64)).bytes = readPoint s.mem x
  rw [BitVec.add_zero]
  rfl

open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8)

theorem Encoding.finish (v : Placed o) {base : Address}
    (r : Encoding o p t) (z : SerialResult base (view (scope base t) t) (view (scope base t) u))
    (intact : ∀ x, ¬(scope base t).exclusive x → u.mem.cells x = t.mem.cells x) : Encoded o p u := by
  refine ⟨z.returns.trans r.link,z.abi.stack.trans r.stack,z.live,?_,?_⟩
  · have val : outputBytes u.mem (BlsG2Compress.ARM64.output t).base = BlsG2Compress.reference (point t) := by
      simpa only [BlsG2Compress.ARM64.output,view_reg,outputBytes,view_mem,restricted_read8,point_view] using z.value
    rw [r.dest,compressedPoint,r.source] at val
    exact val.trans r.acc.signature
  · intro x off away out
    refine Eq.trans (intact x ?_) (r.acc.stable x off away)
    intro hit
    apply hit.elim _ _
    · rw [r.dest];exact out
    · rw [frame,r.stack]
      exact fun hit => off (v.good.localStack 1856 (by change 1856 ≤ 2592; decide) x hit)

theorem compress_children {a b : Caller (compressBase o.pc)} {other : State}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.sp = other.sp) (layout : header o = header other)
    (dest : (output o).base = (output other).base)
    (l : Encoding o p a.cpu) (r : Encoding other p b.cpu) :
    ∃ x y e, e.length ≤ 2179 + BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt o.pc) a.cpu e x ∧ LinkedExecution (imageAt other.pc) b.cpu e y ∧
      Encoded o p x ∧ Encoded other p y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Compress.ARM64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.stack,r.stack,eq]
    · change a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
      rw [l.source,r.source,eq,layout]
    · rw [l.dest,r.dest,dest]
    · rw [l.link,r.link,same]
  obtain ⟨_,_,e,n,ax',by0,hx,hy⟩ := completed_pair (clip a) (clip b)
    ⟨pub.stack,pub.input,pub.output,pub.returnAddress⟩
  obtain ⟨x,ax,vx,fx⟩ := restore_linked_path (scope := scope (compressBase o.pc) a.cpu) ax' a.cpu rfl
  obtain ⟨y,by',vy,fy⟩ := restore_linked_path (scope := scope (compressBase o.pc) b.cpu) by0 b.cpu rfl
  rw [vx] at hx
  rw [vy] at hy
  refine ⟨x,y,e,n,embed_compress ax,?_,l.finish v hx fx,r.finish w hy fy⟩
  rw [← same]
  exact embed_compress by'

#print axioms Compressing.enter
#print axioms compressedPoint
#print axioms Encoding.finish
#print axioms compress_children

end Crypto.BlsAggregate.ARM64
