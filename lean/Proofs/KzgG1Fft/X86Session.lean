import Proofs.KzgG1Fft.X86Replay
import Proofs.KzgG1Fft.X86Move
import Proofs.KzgG1Fft.X86Resume
import Proofs.KzgG1Fft.Protect
import Proofs.KzgG1Fft.X86Grants

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

abbrev States := Bool → Cpu
abbrev Events := List Crypto.X86_64.Event

structure Session where
  req : Request
  frame : Stack
  base : Address
  entry : States
  captured : States
  layout : Layout req frame
  inputs : ∀ b, req.Inputs (view (entry b))
  space : bias frame = 16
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

structure At (b : Bool) (s : Cpu) (p : Boundary) : Prop where
  active : w.Active b s
  mark : Mark w.req w.frame w.base s p

structure Copying (b : Bool) (s : Cpu) (c : Cursor) (i : Nat) : Prop where
  active : w.Active b s
  mark : AtWord w.req w.frame w.base s c i

variable {w} {es : Events} {b : Bool} {p : Boundary} {i : Nat}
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

theorem At.pcEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.rip = t.rip := a.mark.pc.trans z.mark.pc.symm

theorem At.spEq {b' : Bool} (a : w.At b s p) (z : w.At b' t p) :
    s.regs.get .rsp = t.regs.get .rsp := a.mark.regs.stack.trans z.mark.regs.stack.symm

theorem Ready.canonicalAt (h : w.Ready b s) {i : Nat} (hi : i < 296) :
    canonical (w.base + word i) = true := by
  apply (h.rights.code i _).1
  have size : Crypto.Keccak256.byteLength (instructions w.adx) = 296 := by
    cases w.adx <;> decide +kernel
  rw [size]
  exact hi

theorem Ready.pointers (a : w.Ready b s) (g : Registers w.req w.frame s) (hi : i ≤ 8) :
    MayRead (w.auth b) (s.regs.get .rsp + word i) ∧ MayWrite (w.auth b) (s.regs.get .rsp + word i) := by
  rw [g.stack]
  have v := cell w.layout w.space hi
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    exact a.read _ (.inr (v.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ v.valid j hj)))
  · rintro _ ⟨j,hj,rfl⟩
    exact a.write _ (.inr (v.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ v.valid j hj)))

#print axioms Active.same
end Session

end Crypto.Kzg.G1Fft.X86_64
