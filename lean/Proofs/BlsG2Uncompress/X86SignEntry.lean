import Proofs.BlsG2Uncompress.X86SignRoom

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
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
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64.Linked (sumFamily)

abbrev SignedImage (fast : Bool) := RootImage fast ⊕ SignImage fast

def signedFamily (fast : Bool) (base : Val) : Family (SignedImage fast) :=
  sumFamily (rootFamily fast base) (signFamily fast (CallSite.sign.target fast base))

structure SignInputs (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) : Prop where
  room : SignRoom fast base ra a
  call : CallAccess fast base .sign ra a
  bounds : WorkBounds a
  floor : 352 ≤ (a.regs.get .rsp).toNat

theorem Invoke.y_at (h : Invoke fast base .sign ra a s args t) (p : RootBranch fast base ra a ev s x)
    (ok : solve x = some y) : signInput t = packed y := by
  simp only [signInput, h.child.step.first, CallSite.first, h.child.before.stack]
  exact (h.child.coord_eq 96 (by decide)).trans (p.output _ ok)

theorem Invoke.valid_sign (h : Invoke fast base .sign ra a s args t) (p : RootBranch fast base ra a ev s x)
    (ok : solve x = some y) : BlsG2Neg.ValidCoordinate (signInput t) := by
  rw [h.y_at p ok]
  unfold solve BlsFp2Sqrt.reference at ok
  obtain ⟨r, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [packed_eq]
  exact coordinate_valid r

theorem AtChild.same_sign (p : AtChild fast base .sign a s u) (q : AtChild fast base .sign b t v)
    (same : a.regs.get .rsp = b.regs.get .rsp) : SameSign u v := by
  refine ⟨?_, ?_, ?_, p.step.link.trans q.step.link.symm⟩
  all_goals simp only [p.step.stack, q.step.stack, p.step.first, q.step.first, p.step.second, q.step.second,
    CallSite.first, CallSite.second, p.before.stack, q.before.stack, same]

theorem SignCall.keeps (call : SignCall fast (CallSite.sign.target fast base) ra t trail u)
    (h : AtChild fast base .sign a s t) (room : SignInputs fast base ra a) (idx : Nat) (fits : idx + 96 ≤ 384) :
    coord a u idx = coord a s idx := by
  have add := room.bounds.add idx (by omega)
  have out := room.bounds.add 384 (by decide)
  have sub : (a.regs.get .rsp - 352#64).toNat = (a.regs.get .rsp).toNat - 352 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact room.floor)
  have outside := call.outside
  simp only [h.step.stack, h.step.second, CallSite.second, h.before.stack, BitVec.sub_sub] at outside
  apply Eq.trans _ (h.coord_eq idx (by omega))
  unfold coord
  apply congrArg Crypto.BlsFp2Add.Coefficients.bytes
  apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _
  · change (a.regs.get .rsp + BitVec.ofNat 64 idx).toNat + 96 ≤ 2^64
    have := room.bounds.upper
    omega
  · intro p inside
    simp only [Crypto.BlsFp6Neg.fp2Region, Region.Contains] at inside
    have stk : ¬(Region.mk (a.regs.get .rsp - 352#64) 344).Contains p := by
      have := room.floor
      simp only [Region.Contains, sub]; omega
    have dst : ¬(Region.mk (a.regs.get .rsp + 384#64) 8).Contains p := by
      change ¬(Region.mk (a.regs.get .rsp + BitVec.ofNat 64 384) 8).Contains p
      simp only [Region.Contains, out]; omega
    simp only [byteView, Arm64.Memory.ofFn]
    rw [outside p stk dst]

structure Signed (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) (ev : List Event)
    (t : Cpu) (x y : Element) : Prop where
  path : LinkedReplay (signedFamily fast base) ra a ev t
  next : Reached fast base OneSite.finiteZ.offset ra a t
  first : coord a t 0 = x
  second : coord a t 96 = y
  sign : t.mem.readSize .q (a.regs.get .rsp + 384#64) = signValue y

theorem RootBranch.signed (p : RootBranch fast base ra a ev s x) (room : SignInputs fast base ra a)
    (ok : solve x = some y) (h : Invoke fast base .sign ra a s args t)
    (call : SignCall fast (CallSite.sign.target fast base) ra t trail u) :
    Signed fast base ra a (ev ++ args ++ trail) u x (packed y) := by
  refine ⟨((p.path.append (wrapper_root h.path)).sumLeft _).append (call.path.sumRight _),
    h.after room.call.code call.path call.frame, (call.keeps h.child room 0 (by decide)).trans p.value,
    (call.keeps h.child room 96 (by decide)).trans (p.output _ ok), ?_⟩
  have sign := call.sign
  rw [h.y_at p ok] at sign
  simp only [h.child.step.second, CallSite.second, h.child.before.stack] at sign
  exact sign

theorem sign_paired (p : RootBranch fast base ra a ev s x) (q : RootBranch fast base rb b ev t x)
    (l : SignInputs fast base ra a) (r : SignInputs fast base rb b) (same : a.regs.get .rsp = b.regs.get .rsp)
    (ok : solve x = some y) :
    ∃ e u v, e.length ≤ ev.length + 4 + signLimit fast ∧
      Signed fast base ra a e u x (packed y) ∧ Signed fast base rb b e v x (packed y) := by
  obtain ⟨args, u, v, le, h, j⟩ := paired_invoke (p.accept ok) (q.accept ok) l.call r.call same
  obtain ⟨trail, m, n, count, one, two⟩ := sign_pair (h.sign_ready l.room (h.valid_sign p ok))
    (j.sign_ready r.room (j.valid_sign q ok)) (h.child.same_sign j.child same)
  refine ⟨_, _, _, ?_, p.signed l ok h one, q.signed r ok j two⟩
  rw [List.length_append, List.length_append]
  omega

#print axioms Invoke.y_at
#print axioms Invoke.valid_sign
#print axioms AtChild.same_sign
#print axioms SignCall.keeps
#print axioms RootBranch.signed
#print axioms sign_paired

end Crypto.BlsG2Uncompress.X86_64
