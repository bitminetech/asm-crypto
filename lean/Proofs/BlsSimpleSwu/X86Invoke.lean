import Proofs.BlsSimpleSwu.X86Cursor
import Proofs.BlsG2Uncompress.X86ArithmeticRoom

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsG2Uncompress.X86_64 (CallArgs CallFrame Preserved preserved)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure Gate (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop where
  geometry : Geometry a
  image : loaded (instructions fast) base a
  code : CodeAuthority (instructions fast) base ra
  writable : ∀ p, (frame a).Contains p → ra.writable p
  push : LinkAccess ra (source base .squareU a)
  target : ∀ site : CallSite, X86.canonical (site.target fast base) = true
  link : ∀ site : CallSite, X86.canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true

theorem LocalState.preserves (h : LocalState base a s off) (g : Gate fast base ra a) :
    Preserved ra a s := fun p no => h.frame p (fun hit => no (g.writable p hit))

theorem LocalState.loaded (h : LocalState base a s off) (g : Gate fast base ra a) :
    Crypto.X86_64.FieldReplay.loaded (instructions fast) base s := by
  intro j hj
  exact (congrArg UInt8.ofBitVec (h.preserves g _ (g.code.separate _ (g.code.code j hj).2))).trans
    (g.image j hj)

theorem Gate.ready (g : Gate fast base ra a) (h : Cursor base a s site.start) :
    CanInvoke fast site ra s := by
  have link : LinkAccess ra s := by
    have push := g.push
    simp (config := {decide := true}) only [LinkAccess,source,Regs.get_set_ne,Regs.get_set_same,h.stack] at push ⊢
    exact push
  exact link.invoke site h.pc h.live g.code

theorem AtChild.args (h : AtChild fast base site a s t) : CallArgs (slots fast base site a) t := by
  refine ⟨h.step.pc, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [slots, Regs.get_set_ne, h.stack, h.first, h.second]

theorem AtChild.third_slot (h : AtChild fast base site a s t)
    (active : site ∈ [.scale,.denom,.timesA,.exceptionX,.ratio,.plusOne,.normalX,.secondX]) :
    t.regs.get .rdx = (slots fast base site a).regs.get .rdx := by
  simp [slots,h.third active]

theorem AtChild.returned (h : AtChild fast base site a s t) (frame : CallFrame t u) :
    Cursor base a u (site.offset + 5) := by
  refine ⟨frame.pc.trans h.step.link, frame.live, ?_,
    (frame.saved 0).trans (h.step.output.trans h.before.outputPointer),
    (frame.saved 1).trans (h.step.input.trans h.before.inputPointer),
    (frame.saved 2).trans (h.step.table.trans h.before.table)⟩
  rw [frame.stack, h.stack, BitVec.sub_add_cancel]

structure Invoke (fast : Bool) (base : Val) (site : CallSite) (ra : Authority)
    (a s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (profileWrapperFamily fast base) ra s ev t
  child : AtChild fast base site a s t
  kept : Preserved ra (slots fast base site a) t
  link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true

theorem LocalState.invoke (p : LocalState base a s site.start) (r : Gate fast base ra a)
    (path : LinkedReplay (profileWrapperFamily fast base) ra s ev (entered fast site s)) :
    Invoke fast base site ra a s ev (entered fast site s) := by
  have entry := entered_effect site p.cursor.pc p.cursor.live (r.target site)
  exact ⟨path, ⟨p.cursor, entry⟩, (p.preserves r).trans (preserved path), by rw [entry.link]; exact r.link site⟩

theorem paired_invoke (p : LocalState base a s site.start) (q : LocalState base b t site.start)
    (r : Gate fast base ra a) (w : Gate fast base rb b) (same : SamePublic a b) :
    ∃ e u v, e.length ≤ 4 ∧ Invoke fast base site ra a s e u ∧ Invoke fast base site rb b t e v := by
  obtain ⟨e, one, two, le⟩ := invoke_paired site p.cursor.pc q.cursor.pc p.cursor.live q.cursor.live
    (p.cursor.stack.trans (same.work.trans q.cursor.stack.symm)) (p.loaded r) (q.loaded w) r.code w.code
    (r.ready p.cursor) (w.ready q.cursor)
  exact ⟨_, _, _, le, p.invoke r one, q.invoke w two⟩

#print axioms LocalState.preserves
#print axioms LocalState.loaded
#print axioms Gate.ready
#print axioms AtChild.args
#print axioms AtChild.third_slot
#print axioms AtChild.returned
#print axioms LocalState.invoke
#print axioms paired_invoke

end Crypto.BlsSimpleSwu.X86_64
