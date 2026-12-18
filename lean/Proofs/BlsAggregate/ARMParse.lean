import Proofs.BlsAggregate.ARMRound
import Proofs.BlsAggregate.ARMLaunch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Uncompress.ARMImageLiterals
import Proofs.BlsG2Uncompress.ARMAmbientPaths

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (ImageInvocation SerialResult inputBytes_view ambientInvocation ambient_pair_paths readWords_view input inputBytes frame pointBytes)
open EthLib.Cryptography.Bls (G2 BLSSignature)

structure Parsing (o : State) (i : Nat) (k : BLSSignature) (p : G2) (t : State) : Prop where
  entry : t.pc = parseBase o.pc
  link : t.readReg64 .lr = o.pc + 200#64
  regs : Registers o i (side i) t
  live : t.status = .Running
  source : input t = (header o).slot i
  dest : BlsG2Uncompress.ARM64.output t = (layoutAt o).point
  bytes : inputBytes t = k
  acc : Accumulator (layoutAt o) (savedMemory o) i p t.mem

variable {o s t u : State} {i : Nat} {p : G2} {k : BLSSignature} {tail : Signatures}

theorem RoundReady.parse (r : RoundReady o i (k::tail) p s) (v : Placed o) :
    Parsing o i k p (parseEntry s) := by
  obtain ⟨pc,link,sp,src,dst,a,b,c,d,e,m,l⟩ := parse_entry o.pc s r.position.pc
  have regs := r.position.regs
  refine ⟨pc,link,⟨sp.trans regs.stack,a.trans regs.destination,b.trans regs.cursor,
    c.trans regs.count,d.trans regs.left,e.trans regs.right⟩,l.trans r.position.live,?_,?_,?_,?_⟩
  · rw [input,src,regs.cursor]
    rfl
  · rw [BlsG2Uncompress.ARM64.output,dst,regs.stack,Stack.point_eq]
  · unfold inputBytes input
    rw [m,src,regs.cursor]
    exact r.current v
  · rw [m]; exact r.acc

open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem)

theorem Parsing.finish (v : Placed o) {base : Address} {call : ImageInvocation base}
    (r : Parsing o i k p call.cpu) (z : SerialResult (ambientInvocation call.toAmbient)
      (view (BlsG2Uncompress.ARM64.scope base call.cpu) u))
    (intact : ∀ x, ¬(BlsG2Uncompress.ARM64.scope base call.cpu).exclusive x →
      u.mem.cells x = call.cpu.mem.cells x) :
    Decompressed o i k p u := by
  have f : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).point.Contains x →
      u.mem.cells x = call.cpu.mem.cells x := by
    intro x away tmp
    apply intact
    intro hit
    apply hit.elim _ _
    · rw [r.dest];exact tmp
    · rw [frame,r.regs.stack]
      exact fun h => away (v.good.localStack 1824 (by change 1824 ≤ 2592; decide) x h)
  refine ⟨⟨z.returned.trans r.link,⟨z.stack.trans r.regs.stack,
    (z.saved 3).trans r.regs.destination,(z.saved 4).trans r.regs.cursor,
    (z.saved 5).trans r.regs.count,(z.saved 6).trans r.regs.left,
    (z.saved 7).trans r.regs.right⟩,z.live⟩,r.acc.parsed v.good f ?_ ?_⟩
  · have val := z.status
    simpa only [ambientInvocation,BlsG2Uncompress.ARM64.ImageInvocation.toAmbient,view_reg,inputBytes_view,r.bytes] using val
  · intro q success
    have h := z.resultPoint q (by
      simpa only [ambientInvocation,BlsG2Uncompress.ARM64.ImageInvocation.toAmbient,inputBytes_view,r.bytes] using success)
    have h : pointBytes call.cpu u = q := by
      simpa only [pointBytes,BlsG2Double.readPoint,ambientInvocation,
        BlsG2Uncompress.ARM64.ImageInvocation.toAmbient,BlsG2Uncompress.ARM64.output,
        view_reg,view_mem,BlsFp6Neg.readFp2,readWords_view] using h
    rw [pointBytes,r.dest,Stack.point_eq] at h
    exact h

theorem parse_children {a b : ImageInvocation (parseBase o.pc)} {other : State}
    (v : Placed o) (w : Placed other) (same : o.pc = other.pc)
    (stack : o.sp = other.sp) (layout : header o = header other)
    (l : Parsing o i k p a.cpu) (r : Parsing other i k p b.cpu) :
    ∃ x y e, e.length ≤ BlsG2Uncompress.ARM64.pairedBound ∧
      LinkedExecution (imageAt o.pc) a.cpu e x ∧ LinkedExecution (imageAt other.pc) b.cpu e y ∧
      Decompressed o i k p x ∧ Decompressed other i k p y := by
  have eq : layoutAt o = layoutAt other := by rw [layoutAt,layoutAt,stack]
  have pub : BlsG2Uncompress.ARM64.SamePublic a.cpu b.cpu := by
    constructor
    · rw [l.regs.stack,r.regs.stack,eq]
    · rw [l.source,r.source,layout]
    · rw [l.dest,r.dest,eq]
    · rw [l.link,r.link,same]
    · rw [l.bytes,r.bytes]
  obtain ⟨_,_,x,y,e,n,ax,by',_,_,va,vb,hx,hy,_,_,fa,fb⟩ :=
    ambient_pair_paths a.toAmbient b.toAmbient pub
  rw [va] at hx
  rw [vb] at hy
  refine ⟨x,y,e,n,embed_parse ax,?_,l.finish v hx fa,r.finish w hy fb⟩
  rw [← same]
  exact embed_parse by'

#print axioms RoundReady.parse
#print axioms Parsing.finish
#print axioms parse_children

end Crypto.BlsAggregate.ARM64
