import Proofs.KzgG1Lincomb.X86Operations
import Proofs.KzgG1Lincomb.X86Replay
import Proofs.KzgG1Lincomb.Protect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev view (s : Cpu) := Crypto.X86_64.byteView s.mem

def Live (s : Cpu) := s.ms = none
def returnSite (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

def site : Site → Nat
  | .canonical => 129
  | .bucket => 317
  | .running => 393
  | .sum => 449
  | .total => 507
  | .twice => 571

open Crypto.Kzg.G1Lincomb.Image
def delta (adx : Bool) (op : Site) := if op = .canonical then canonicalDelta adx else addDelta adx

def receiver (adx : Bool) (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta adx op)
def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 5)

def Params (r : Request) (f : Stack) (c : Cursor) (op : Site) (s : Cpu) :=
  s.regs.get .rdi = (op.first r f c).base ∧ s.regs.get .rsi = op.arg1 r f c ∧
  (op ≠ .canonical → s.regs.get .rdx = (op.dest r f c).base)

abbrev States := Bool → Cpu
abbrev Events := List Crypto.X86_64.Event

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Enough req frame
  inputs : ∀ b, req.Inputs (view (entry b))
  adx : Bool
  auth : Bool → Crypto.Baseline.Authority

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.X86_64.Linked.LinkedReplay (mainFamily w.adx w.base) (w.auth b)

structure Ready (b : Bool) (s : Cpu) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded (instructions w.adx) w.base s
  rights : Crypto.Poly1305.X86_64.CodeAuthority (instructions w.adx) w.base (w.auth b)
  read : ∀ p, available w.req w.frame p → canonical p = true ∧ (w.auth b).readable p
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → canonical p = true ∧ (w.auth b).writable p

structure Active (b : Bool) (s : Cpu) : Prop where
  ready : w.Ready b s
  intact : Intact w.req w.frame (view (w.entry b)) (view s)
  saved : ∀ p, w.frame.savedArea.Contains p → (view s).cells p = (view (w.captured b)).cells p

variable {w} {es : Events} {b : Bool} {i : Nat}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.path {off : Nat} {ops : List Instr} (h : w.Ready b s)
    (checked : checkFragment w.adx off ops = true)
    (site : s.rip = w.base + word off)
    (perm : Crypto.Poly1305.X86_64.DataGrants (w.auth b) ops s)
    (ok : (execute ops s).ms = none) :
    w.Parent b s (parentTrace ops s) (execute ops s) :=
  fragment_replay checked site h.code h.rights perm ok

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  exact ⟨path.keeps_code ⟨h.rights.code,h.rights.separate⟩ h.code,h.rights,h.read,h.write⟩

theorem Active.step (a : w.Active b s) (ready : w.Ready b t) (h : Protected w.req w.frame (view s) (view t)) :
    w.Active b t := ⟨ready,a.intact.trans h.toIntact,fun q hq => (h.saved q hq).trans (a.saved q hq)⟩

theorem Active.same (a : w.Active b s) (path : w.Parent b s es t) (e : t.mem = s.mem) :
    w.Active b t := a.step (a.ready.keep path) (.same (by unfold view;rw [e]))

theorem local_perm (path : w.Parent b s es t) : ∀ p, (view t).perm p = (view s).perm p :=
  fun _ => rfl

theorem Ready.canonicalAt (h : w.Ready b s) {i : Nat} (hi : i < 642) :
    canonical (w.base + word i) = true := by
  apply (h.rights.code i _).1
  have size : Crypto.Keccak256.byteLength (instructions w.adx) = 642 := by
    cases w.adx <;> decide +kernel
  rw [size]
  exact hi

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : Cpu) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.n op
  site : u.rip = receiver w.adx w.base op
  stack : u.regs.get .rsp = w.frame.low - 8#64
  linkReg : returnSite u = link w.base op
  live : u.ms = none
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = returnSite s
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  vals : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .rbp = s.regs.get .rbp
  roots : t.regs.get .r12 = s.regs.get .r12
  depth : t.regs.get .r14 = s.regs.get .r14
  stride : t.regs.get .r15 = s.regs.get .r15
  index : t.regs.get .r13 = s.regs.get .r13

structure Family (w : Session) where
  path : Bool → Cpu → Events → Cpu → Prop
  embed : ∀ {b s es t}, w.Parent b s es t → path b s es t
  append : ∀ {b s es t fs u}, path b s es t → path b t fs u → path b s (es ++ fs) u
  cost : Nat
  enough : 100 ≤ cost

namespace Family

variable {a : Family w} {op : Site} {u : Cpu} {c : Cursor}

structure Child (a : Family w) (b : Bool) (op : Site) (c : Cursor) (u : Cpu) (es : Events) (t : Cpu) : Prop where
  run : a.path b u es t
  ready : w.Ready b t
  kept : Kept u t
  perm : ∀ p, (view t).perm p = (view u).perm p
  frame : Frame w.frame (op.dest w.req w.frame c) (view u) (view t)
  result : ChildResult w.req w.frame c (view u) (view t) op

structure Callees (a : Family w) : Prop where
  target : ∀ op, canonical (receiver w.adx w.base op) = true
  room : 8 ≤ w.frame.child
  invoke : ∀ {c : Cursor} {U : States} (op : Site), (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

end Family
end Session
end Crypto.Kzg.G1Lincomb.X86_64
