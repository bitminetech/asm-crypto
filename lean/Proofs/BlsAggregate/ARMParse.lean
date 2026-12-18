import Proofs.BlsAggregate.ARMRound
import Proofs.BlsAggregate.ARMLaunch
import Proofs.BlsAggregate.ChildStack
import Proofs.BlsG2Uncompress.ARMPairedSerial

set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG2Uncompress.ARM64 (Invocation SerialResult input inputBytes frame pointBytes)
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

theorem Parsing.finish (v : Placed o) {base : Address} {call : Invocation base}
    (r : Parsing o i k p call.cpu) (z : SerialResult call u) :
    Decompressed o i k p u := by
  have f : ∀ x, ¬(layoutAt o).callee.Contains x → ¬(layoutAt o).point.Contains x →
      u.mem.cells x = call.cpu.mem.cells x := by
    intro x away tmp
    apply z.frame
    · rw [frame,r.regs.stack]
      exact fun h => away (v.good.localStack 1824 (by change 1824 ≤ 2592; decide) x h)
    · rw [r.dest]; exact tmp
  refine ⟨⟨z.returned.trans r.link,⟨z.stack.trans r.regs.stack,
    (z.saved 3).trans r.regs.destination,(z.saved 4).trans r.regs.cursor,
    (z.saved 5).trans r.regs.count,(z.saved 6).trans r.regs.left,
    (z.saved 7).trans r.regs.right⟩,z.live⟩,r.acc.parsed v.good f ?_ ?_⟩
  · rw [z.status,r.bytes]
  · intro q success
    have h := z.resultPoint q (by rw [r.bytes];exact success)
    rw [pointBytes,r.dest,Stack.point_eq] at h
    exact h

theorem parse_children {a b : Invocation (parseBase o.pc)} {other : State}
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
  obtain ⟨x,y,e,n,ax,by',hx,hy⟩ := BlsG2Uncompress.ARM64.paired_serial a b pub
  refine ⟨x,y,e,n,embed_parse ax,?_,l.finish v hx,r.finish w hy⟩
  rw [← same]
  exact embed_parse by'

#print axioms RoundReady.parse
#print axioms Parsing.finish
#print axioms parse_children

end Crypto.BlsAggregate.ARM64
