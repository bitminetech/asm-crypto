import Proofs.BlsG2Uncompress.X86ArithmeticRoom

set_option maxRecDepth 25000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

def callSlots (fast : Bool) (base : Val) (site : CallSite) (a : Cpu) : Cpu :=
  let src := { a with rip := base + BitVec.ofNat 64 site.start }
  { a with
    rip := site.target fast base
    regs := (((a.regs.set .rsp (a.regs.get .rsp - 8#64)).set .rdi (site.first src)).set .rsi
      (site.second src)).set .rdx (site.third src) }

structure AtOffset (base : Val) (off : Nat) (a s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 off
  live : s.ms = none
  stack : s.regs.get .rsp = a.regs.get .rsp
  input : s.regs.get .rbx = a.regs.get .rbx
  output : s.regs.get .rbp = a.regs.get .rbp
  header : s.regs.get .r12 = a.regs.get .r12

theorem SquareInput.at_square (h : SquareInput base a s x) : AtOffset base CallSite.square.start a s :=
  ⟨h.pc, h.live, h.stack, h.input, h.output, h.header⟩

structure AtChild (fast : Bool) (base : Val) (site : CallSite) (a s t : Cpu) : Prop where
  before : AtOffset base site.start a s
  step : Entered fast base site s t

theorem AtChild.slots (h : AtChild fast base site a s t) : CallArgs (callSlots fast base site a) t := by
  refine ⟨h.step.pc, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [callSlots, Regs.get_set_ne, h.step.stack, h.before.stack]
  · rw [h.step.first]
    cases site <;> simp (config := {decide := true}) [callSlots, Regs.get_set_ne, CallSite.first, h.before.stack]
  · rw [h.step.second]
    cases site <;> simp (config := {decide := true}) [callSlots, Regs.get_set_ne, CallSite.second,
      h.before.stack, h.before.pc, h.before.output]

theorem AtChild.third (h : AtChild fast base site a s t) (active : site = .cube ∨ site = .add) :
    t.regs.get .rdx = (callSlots fast base site a).regs.get .rdx := by
  rw [h.step.third]
  rcases active with rfl | rfl <;> simp [callSlots, CallSite.third, h.before.stack]

theorem AtChild.returned (h : AtChild fast base site a s t) (frame : CallFrame t u) :
    AtOffset base (site.offset + 5) a u := by
  refine ⟨frame.pc.trans h.step.link, frame.live, ?_, (frame.saved 0).trans (h.step.input.trans h.before.input),
    (frame.saved 1).trans (h.step.output.trans h.before.output), (frame.saved 2).trans (h.step.header.trans h.before.header)⟩
  rw [frame.stack, h.step.stack, BitVec.sub_add_cancel, h.before.stack]

theorem AtChild.read (h : AtChild fast base site a s t) (idx : Nat) (fits : idx + 96 ≤ 408) :
    readFp2 (byteView t.mem) (a.regs.get .rsp + BitVec.ofNat 64 idx) =
      readFp2 (byteView s.mem) (a.regs.get .rsp + BitVec.ofNat 64 idx) := by
  rw [← h.before.stack, readFp2, readFp2, BitVec.add_assoc, ← BitVec.ofNat_add,
    h.step.words idx (by omega), h.step.words (idx + 48) (by omega)]

theorem AtChild.readX (h : AtChild fast base site a s t) :
    readFp2 (byteView t.mem) (a.regs.get .rsp) = readFp2 (byteView s.mem) (a.regs.get .rsp) := by
  simpa only [BitVec.add_zero] using h.read 0 (by decide)

structure CallAccess (fast : Bool) (base : Val) (site : CallSite) (ra : Authority) (a : Cpu) : Prop where
  code : CodeAuthority (instructions fast) base ra
  access : LinkAccess ra a
  target : X86.canonical (site.target fast base) = true
  link : X86.canonical (base + BitVec.ofNat 64 (site.offset + 5)) = true

theorem CallAccess.ready (r : CallAccess fast base site ra a) (h : AtOffset base site.start a s) :
    CanInvoke fast site ra s := by
  have link : LinkAccess ra s := by unfold LinkAccess; rw [h.stack]; exact r.access
  exact link.invoke site h.pc h.live r.code

structure Reached (fast : Bool) (base : Val) (off : Nat) (ra : Authority) (a s : Cpu) : Prop where
  cursor : AtOffset base off a s
  kept : Preserved ra a s
  image : loaded (instructions fast) base s

structure Invoke (fast : Bool) (base : Val) (site : CallSite) (ra : Authority)
    (a s : Cpu) (ev : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (profileWrapperFamily fast base) ra s ev t
  child : AtChild fast base site a s t
  kept : Preserved ra a t
  link : X86.canonical (t.mem.readSize .q (t.regs.get .rsp)) = true
  image : loaded (instructions fast) base t

theorem Reached.invoke (p : Reached fast base site.start ra a s) (r : CallAccess fast base site ra a)
    (path : LinkedReplay (profileWrapperFamily fast base) ra s ev (entered fast site s)) :
    Invoke fast base site ra a s ev (entered fast site s) := by
  have entry := entered_effect site p.cursor.pc p.cursor.live r.target
  exact ⟨path, ⟨p.cursor, entry⟩, p.kept.trans (preserved path), by rw [entry.link]; exact r.link,
    path.keeps_code ⟨r.code.code, r.code.separate⟩ p.image⟩

theorem paired_invoke (p : Reached fast base site.start ra a s) (q : Reached fast base site.start rb b t)
    (r : CallAccess fast base site ra a) (w : CallAccess fast base site rb b)
    (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, e.length ≤ 4 ∧ Invoke fast base site ra a s e u ∧ Invoke fast base site rb b t e v := by
  obtain ⟨e, one, two, le⟩ := invoke_paired site p.cursor.pc q.cursor.pc p.cursor.live q.cursor.live
    (p.cursor.stack.trans (same.trans q.cursor.stack.symm)) p.image q.image r.code w.code
    (r.ready p.cursor) (w.ready q.cursor)
  exact ⟨_, _, _, le, p.invoke r one, q.invoke w two⟩

#print axioms SquareInput.at_square
#print axioms AtChild.slots
#print axioms AtChild.third
#print axioms AtChild.returned
#print axioms AtChild.read
#print axioms AtChild.readX
#print axioms CallAccess.ready
#print axioms Reached.invoke
#print axioms paired_invoke

end Crypto.BlsG2Uncompress.X86_64
