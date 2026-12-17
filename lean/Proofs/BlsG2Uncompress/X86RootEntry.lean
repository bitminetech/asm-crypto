import Proofs.BlsG2Uncompress.X86RootRoom

set_option maxRecDepth 25000
set_option maxHeartbeats 1150000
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

open Crypto.BlsFp2Sqrt.X86_64
open Crypto.BlsFpMul.X86_64 (Readable)
open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.Linked (sumFamily)
variable {args trail : List Event}

abbrev RootImage (fast : Bool) := CurveImage fast ⊕ Crypto.BlsFp2Sqrt.X86_64.Image

def rootFamily (fast : Bool) (base : Val) : Family (RootImage fast) :=
  sumFamily (curveFamily fast base) (@Crypto.BlsFp2Sqrt.X86_64.family ⟨fast⟩ (CallSite.sqrt.target fast base))

theorem wrapper_root (path : LinkedReplay (profileWrapperFamily fast base) ra s ev t) :
    LinkedReplay (rootFamily fast base) ra s ev t := ((wrapper_power path).sumLeft _).sumLeft _

structure RootInputs (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop where
  room : @RootRoom ⟨fast⟩ (CallSite.sqrt.target fast base) ra (callSlots fast base .sqrt a)
  call : CallAccess fast base .sqrt ra a
  bounds : WorkBounds a
  floor : 1272 ≤ (a.regs.get .rsp).toNat

theorem Invoke.rhs_at (h : Invoke fast base .sqrt ra a s args t) (p : Radicand fast base ra a ev s x) :
    rootInput t = rhs x := by
  simp only [rootInput, h.child.step.first, CallSite.first, h.child.before.stack]
  exact (h.child.coord_eq 192 (by decide)).trans p.radicand

theorem Invoke.root_resources (h : Invoke fast base .sqrt ra a s args t)
    (room : RootInputs fast base ra a) (p : Radicand fast base ra a ev s x) :
    ∃ c : @Resources ⟨fast⟩ (CallSite.sqrt.target fast base), @Resources.authority ⟨fast⟩ _ c = ra ∧ @Resources.cpu ⟨fast⟩ _ c = t := by
  letI : SqrtBuild := ⟨fast⟩
  exact room.room.enter h.child.slots h.child.step.live h.kept h.link (h.rhs_at p)

theorem root_public [build : SqrtBuild] {c d : Resources (CallSite.sqrt.target fast base)}
    (p : AtChild fast base .sqrt a s c.cpu) (q : AtChild fast base .sqrt b t d.cpu)
    (same : a.regs.get .rsp = b.regs.get .rsp) (input : rootInput c.cpu = rootInput d.cpu) :
    SamePublic (clipped c) (clipped d) := by
  refine ⟨?_, ?_, ?_, p.step.link.trans q.step.link.symm, ?_⟩
  · change c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
    simp only [p.step.first, q.step.first, CallSite.first, p.before.stack, q.before.stack, same]
  · change c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
    simp only [p.step.second, q.step.second, CallSite.second, p.before.stack, q.before.stack, same]
  · change c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
    rw [p.step.stack, q.step.stack, p.before.stack, q.before.stack, same]
  · change accepted c.cpu = accepted d.cpu
    rw [accepted, accepted, root_input_eq, root_input_eq, input]

def solve (x : Element) := BlsFp2Sqrt.reference (rhs x)

structure Rooted (fast : Bool) (base : Val) (ra : Authority) (a : Cpu)
    (ev : List Event) (t : Cpu) (x : Element) : Prop where
  path : LinkedReplay (rootFamily fast base) ra a ev t
  next : Reached fast base StatusSite.sqrt.offset ra a t
  value : coord a t 0 = x
  status : t.regs.get .rax = if (solve x).isSome then 0#64 else 10#64
  output : ∀ y, solve x = some y → coord a t 96 = packed y

theorem Radicand.root_done (p : Radicand fast base ra a ev s x) (room : RootInputs fast base ra a)
    (h : Invoke fast base .sqrt ra a s args t)
    (call : @RootCall ⟨fast⟩ (CallSite.sqrt.target fast base) ra t trail u) :
    Rooted fast base ra a (ev ++ args ++ trail) u x := by
  letI : SqrtBuild := ⟨fast⟩
  have keep := (call.writes h.child).coord_eq room.bounds room.floor (by decide) 0 (by decide) (by decide)
  have pre := p.path.append ((wrapper_power h.path).sumLeft _)
  refine ⟨(pre.sumLeft _).append (call.path.sumRight _), h.after room.call.code call.path call.frame,
    keep.trans ((h.child.coord_eq 0 (by decide)).trans p.value), ?_, ?_⟩
  · rw [call.status, h.rhs_at p]; rfl
  · intro y ok
    have value := call.value y (by rw [h.rhs_at p]; exact ok)
    simp only [h.child.step.second, CallSite.second, h.child.before.stack] at value
    exact value

theorem root_paired (p : Radicand fast base ra a ev s x) (q : Radicand fast base rb b ev t x)
    (l : RootInputs fast base ra a) (r : RootInputs fast base rb b) (same : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ e u v, e.length ≤ ev.length + 4 + Crypto.BlsFp2Sqrt.X86_64.instructionBound ∧
      Rooted fast base ra a e u x ∧ Rooted fast base rb b e v x := by
  letI : SqrtBuild := ⟨fast⟩
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke p.next q.next l.call r.call same
  obtain ⟨c, rfl, rfl⟩ := h.root_resources l p
  obtain ⟨d, rfl, rfl⟩ := j.root_resources r q
  have sameInput := (h.rhs_at p).trans (j.rhs_at q).symm
  have pub := root_public (a := a) (b := b) (fast := fast) (base := base) (c := c) (d := d) h.child j.child same sameInput
  obtain ⟨trail, m, n, count, one, two⟩ := root_pair c d pub
  refine ⟨_, _, _, ?_, p.root_done l h one, q.root_done r j two⟩
  rw [List.length_append, List.length_append]
  omega

#print axioms wrapper_root
#print axioms Invoke.rhs_at
#print axioms Invoke.root_resources
#print axioms root_public
#print axioms Radicand.root_done
#print axioms root_paired

end Crypto.BlsG2Uncompress.X86_64
