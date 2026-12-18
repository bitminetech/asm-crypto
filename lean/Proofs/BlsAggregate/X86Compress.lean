import Proofs.BlsAggregate.X86Parse
import Proofs.BlsG2Compress.X86Complete
import Proofs.BlsG2Compress.X86ADXComplete

set_option maxRecDepth 23000
set_option maxHeartbeats 3800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView read64_write64)
open Crypto.BlsG2Compress (outputBytes)
open Crypto.BlsG2Compress.X86_64 (point)
open Crypto.BlsG2Double (readPoint)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)

structure Encoding (o : Cpu) (p : G2) (t : Cpu) : Prop where
  entry : t.rip = Child.compress.receiver o.rip
  link : t.mem.readSize .q (t.regs.get .rsp) = o.rip + 419#64
  stack : t.regs.get .rsp = (layoutAt o).low - 8#64
  live : t.ms = none
  source : t.regs.get .rdi = (layoutAt o).address (side (header o).count)
  dest : t.regs.get .rsi = (output o).base
  acc : Accumulator (layoutAt o) (savedMemory o) (header o).count p (byteView t.mem)

structure Encoded (o : Cpu) (p : G2) (t : Cpu) : Prop where
  pc : t.rip = o.rip + 419#64
  stack : t.regs.get .rsp = (layoutAt o).low
  live : t.ms = none
  bytes : outputBytes (byteView t.mem) (output o).base = pointToSignature p
  frame : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).workspace.Contains x →
    ¬(output o).Contains x → (byteView t.mem).cells x = (savedMemory o).cells x

variable {o s t u : Cpu} {p : G2}

theorem Compressing.enter (v : Placed o) (a : Compressing o p s) : Encoding o p (compressEntry o.rip s) := by
  obtain ⟨pc,sp,x,dst,_,_,_,_,_,m,l⟩ := compress_entry o.rip s a.position.pc a.position.live
  have r := a.position.regs
  refine ⟨pc,?_,?_,l,x.trans r.left,dst.trans r.destination,a.acc.scratch v.good (push_outside v r.stack _ m)⟩
  · rw [sp,m,read64_write64];rfl
  · rw [sp,r.stack]

theorem compressedPoint (s : Cpu) : point s = readPoint (byteView s.mem) (s.regs.get .rdi) := by
  let x := s.regs.get .rdi
  change Crypto.BlsG2Neg.Point.mk (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (x + 0#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (x + 96#64)).bytes
    (Crypto.BlsFp6Neg.readFp2 (byteView s.mem) (x + 192#64)).bytes = readPoint (byteView s.mem) x
  rw [BitVec.add_zero]
  rfl

theorem Encoding.finish (v : Placed o) (r : Encoding o p t)
    (pc : u.rip = t.mem.readSize .q (t.regs.get .rsp)) (sp : u.regs.get .rsp = t.regs.get .rsp + 8#64)
    (live : u.ms = none)
    (val : outputBytes (byteView u.mem) (t.regs.get .rsi) = BlsG2Compress.reference (point t))
    (frame : ∀ x, ¬(BlsG2Compress.X86_64.scope (Child.compress.receiver o.rip) t).exclusive x →
      u.mem.read x = t.mem.read x) : Encoded o p u := by
  refine ⟨pc.trans r.link,?_,live,?_,?_⟩
  · rw [sp,r.stack,BitVec.sub_add_cancel]
  · rw [r.dest,compressedPoint,r.source] at val
    exact val.trans r.acc.signature
  · intro x off away out
    have eq := frame x (by
      rintro (hit|hit)
      · apply out
        change (Region.mk (t.regs.get .rsi) 96).Contains x at hit
        rw [r.dest] at hit
        exact hit
      · change (Crypto.HMACSHA256.stackRegion (t.regs.get .rsp) 1784).Contains x at hit
        rw [r.stack] at hit
        exact off (v.good.pushStack 1784 (by change 1784 + 8 ≤ 2464;decide) x hit))
    refine Eq.trans ?_ (r.acc.stable x off away)
    simp only [byteView,Arm64.Memory.ofFn,eq]

theorem compress_children {a b : BlsG2Compress.X86_64.Invocation (Child.compress.receiver o.rip)} {other : Cpu}
    (v : Placed o) (w : Placed other) (same : o.rip = other.rip)
    (stack : o.regs.get .rsp = other.regs.get .rsp) (layout : header o = header other)
    (dest : (output o).base = (output other).base)
    (l : Encoding o p a.cpu) (r : Encoding other p b.cpu) :
    ∃ m n x y e f, ((BlsG2Compress.X86_64.affineTrace (Child.compress.receiver o.rip) a.cpu ++ e) ++ f).length ≤
      BlsG2Compress.X86_64.instructionBound ∧ BlsG2Compress.X86_64.Serial a m x e f ∧
      BlsG2Compress.X86_64.Serial b n y e f ∧ Encoded o p x ∧ Encoded other p y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Compress.X86_64.SamePublic a.cpu b.cpu := by
    constructor
    · exact l.stack.trans ((congrArg (fun z : Stack => z.low - 8#64) eq).trans r.stack.symm)
    · change a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
      rw [l.source,r.source,eq,layout]
    · exact l.dest.trans (dest.trans r.dest.symm)
    · exact l.link.trans ((congrArg (fun base => base + 419#64) same).trans r.link.symm)
  obtain ⟨m,n,x,y,e,f,k,ax,by'⟩ := BlsG2Compress.X86_64.complete_pair a b pub
  exact ⟨m,n,x,y,e,f,k,ax,by',
    l.finish v ax.result.returns ax.result.stackValue ax.result.live ax.result.bytes ax.unchanged,
    r.finish w by'.result.returns by'.result.stackValue by'.result.live by'.result.bytes by'.unchanged⟩

theorem compress_children_adx {a b : BlsG2Compress.X86_64.ADX.Invocation (Child.compress.receiver o.rip)} {other : Cpu}
    (v : Placed o) (w : Placed other) (same : o.rip = other.rip)
    (stack : o.regs.get .rsp = other.regs.get .rsp) (layout : header o = header other)
    (dest : (output o).base = (output other).base)
    (l : Encoding o p a.cpu) (r : Encoding other p b.cpu) :
    ∃ m n x y e f, ((BlsG2Compress.X86_64.ADX.affineTrace (Child.compress.receiver o.rip) a.cpu ++ e) ++ f).length ≤
      BlsG2Compress.X86_64.ADX.instructionBound ∧ BlsG2Compress.X86_64.ADX.Serial a m x e f ∧
      BlsG2Compress.X86_64.ADX.Serial b n y e f ∧ Encoded o p x ∧ Encoded other p y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Compress.X86_64.ADX.SamePublic a.cpu b.cpu := by
    constructor
    · exact l.stack.trans ((congrArg (fun z : Stack => z.low - 8#64) eq).trans r.stack.symm)
    · change a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
      rw [l.source,r.source,eq,layout]
    · exact l.dest.trans (dest.trans r.dest.symm)
    · exact l.link.trans ((congrArg (fun base => base + 419#64) same).trans r.link.symm)
  obtain ⟨m,n,x,y,e,f,k,ax,by'⟩ := BlsG2Compress.X86_64.ADX.complete_pair a b pub
  exact ⟨m,n,x,y,e,f,k,ax,by',
    l.finish v ax.result.returns ax.result.stackValue ax.result.live ax.result.bytes ax.unchanged,
    r.finish w by'.result.returns by'.result.stackValue by'.result.live by'.result.bytes by'.unchanged⟩

#print axioms Compressing.enter
#print axioms compressedPoint
#print axioms Encoding.finish
#print axioms compress_children
#print axioms compress_children_adx

end Crypto.BlsAggregate.X86_64
