import Proofs.KzgG1Lincomb.ARMOperations
import Proofs.BlsFp2Inverse.ARMStage
import Proofs.KzgG1Lincomb.ARMReplay
import Proofs.KzgG1Lincomb.Protect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.G1Fft (Frame)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev word (n : Nat) := BitVec.ofNat 64 n
abbrev view (s : State) := s.mem

def Live (s : State) := s.status = .Running
def returnSite (s : State) := s.readReg64 .lr

def site : Site → Nat
  | .canonical => 124
  | .bucket => 276
  | .running => 340
  | .sum => 384
  | .total => 436
  | .twice => 492

open Crypto.Kzg.G1Lincomb.Image
def delta (op : Site) := if op = .canonical then arm64CanonicalDelta else arm64AddDelta

def receiver (base : Address) (op : Site) := base + BitVec.ofInt 64 (delta op)
def link (base : Address) (op : Site) := base + BitVec.ofNat 64 (site op + 4)

def Params (r : Request) (f : Stack) (c : Cursor) (op : Site) (s : State) :=
  s.readReg64 .x0 = (op.first r f c).base ∧ s.readReg64 .x1 = op.arg1 r f c ∧
  (op ≠ .canonical → s.readReg64 .x2 = (op.dest r f c).base)

abbrev States := Bool → State
abbrev Events := List InstructionObservation

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Enough req frame
  inputs : ∀ b, req.Inputs (view (entry b))

namespace Session
variable (w : Session)

abbrev Parent (b : Bool) := Crypto.ARM64.Linked.LinkedExecution (imageAt w.base)

def constant : Region := ⟨w.base + 6752#64,144⟩

structure Ready (b : Bool) (s : State) : Prop where
  code : (wrapper w.base).CodeLoaded s.mem
  can : ∀ p, available w.req w.frame p ∨ w.constant.Contains p → s.mem.canRead p 1 = true
  write : ∀ p, w.req.writable p ∨ w.frame.area.Contains p → s.mem.canWrite p 1 = true

structure Active (b : Bool) (s : State) : Prop where
  ready : w.Ready b s
  intact : Intact w.req w.frame (view (w.entry b)) (view s)
  saved : ∀ p, w.frame.savedArea.Contains p → (view s).cells p = (view (w.captured b)).cells p

variable {w} {es : Events} {b : Bool} {i : Nat}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)

theorem Ready.read (h : w.Ready b s) (p : Address) (hp : available w.req w.frame p) :
    s.mem.canRead p 1 = true := h.can p (.inl hp)

theorem Ready.path {off : Nat} {ops : List Arm64.Instr} (h : w.Ready b s)
    (checked : Crypto.Poly1305.ARM64.checkStraightLine wrapper off ops = true)
    (site : s.pc = w.base + word off)
    (ok : (runDecoded ops s).status = .Running) :
    w.Parent b s (decodedEvents ops s) (runDecoded ops s) :=
  segment checked site h.code ok

theorem Ready.keep (h : w.Ready b s) (path : w.Parent b s es t) : w.Ready b t := by
  have perm := path.keeps_permissions
  refine ⟨path.keeps_code h.code,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  exact Crypto.BlsFp2Inverse.ARM64.keeps_read path p 1 (h.can p hp)


theorem Active.step (a : w.Active b s) (ready : w.Ready b t) (h : Protected w.req w.frame (view s) (view t)) :
    w.Active b t := ⟨ready,a.intact.trans h.toIntact,fun q hq => (h.saved q hq).trans (a.saved q hq)⟩

theorem Active.same (a : w.Active b s) (path : w.Parent b s es t) (e : t.mem = s.mem) :
    w.Active b t := a.step (a.ready.keep path) (.same (by unfold view;rw [e]))

theorem local_perm (path : w.Parent b s es t) : ∀ p, (view t).perm p = (view s).perm p :=
  path.keeps_permissions

structure Incoming (w : Session) (b : Bool) (op : Site) (c : Cursor) (u : State) : Prop where
  active : w.Active b u
  valid : c.Valid w.req.n op
  site : u.pc = receiver w.base op
  stack : u.sp = w.frame.low
  linkReg : returnSite u = link w.base op
  live : u.status = .Running
  params : Params w.req w.frame c op u
  input : ChildInputs w.req w.frame c (view u) op

structure Kept (s t : State) : Prop where
  live : t.status = .Running
  pc : t.pc = returnSite s
  stack : t.sp = s.sp
  vals : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20
  roots : t.readReg64 .x21 = s.readReg64 .x21
  depth : t.readReg64 .x23 = s.readReg64 .x23
  stride : t.readReg64 .x24 = s.readReg64 .x24
  index : t.readReg64 .x25 = s.readReg64 .x25
  frame : t.readReg64 .x22 = s.readReg64 .x22
  low : t.readReg64 .x26 = s.readReg64 .x26
  high : t.readReg64 .x27 = s.readReg64 .x27

structure Family (w : Session) where
  path : Bool → State → Events → State → Prop
  embed : ∀ {b s es t}, w.Parent b s es t → path b s es t
  append : ∀ {b s es t fs u}, path b s es t → path b t fs u → path b s (es ++ fs) u
  cost : Nat
  enough : 100 ≤ cost

namespace Family

variable {a : Family w} {op : Site} {u : State} {c : Cursor}

structure Child (a : Family w) (b : Bool) (op : Site) (c : Cursor) (u : State) (es : Events) (t : State) : Prop where
  run : a.path b u es t
  ready : w.Ready b t
  kept : Kept u t
  perm : ∀ p, (view t).perm p = (view u).perm p
  frame : Frame w.frame (op.dest w.req w.frame c) (view u) (view t)
  result : ChildResult w.req w.frame c (view u) (view t) op

structure Callees (a : Family w) : Prop where
  invoke : ∀ {c : Cursor} {U : States} (op : Site), (∀ b, w.Incoming b op c (U b)) →
    ∃ (es : Events) (T : States), 7 + es.length ≤ a.cost ∧ ∀ b, Child a b op c (U b) es (T b)

end Family
end Session
end Crypto.Kzg.G1Lincomb.ARM64
