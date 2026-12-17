import Proofs.BlsG2Uncompress.X86ZValue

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
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

structure ZRoom (base : Val) (ra : Authority) (a : Cpu) : Prop where
  src : (Region.mk (oneAddress base) 48).Valid
  frozen : Frozen ra (Region.mk (oneAddress base) 48)
  literal : (readWords (byteView a.mem) (oneAddress base)).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus)
  point : (pointRegion (a.regs.get .rsp)).Valid
  sep : (pointRegion (a.regs.get .rsp)).Disjoint (Region.mk (oneAddress base) 48)
  slot : (Region.mk (a.regs.get .rsp + 384#64) 8).Valid
  apart : (Region.mk (a.regs.get .rsp + 384#64) 8).Disjoint (pointRegion (a.regs.get .rsp))
  read : ∀ i < 6, ∀ p, DataByte ⟨false, oneAddress base + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ ra.readable p
  write : ∀ off ∈ [192, 240], ∀ i < 6, ∀ p,
    DataByte ⟨true, a.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i), 8⟩ p →
      X86.canonical p = true ∧ ra.writable p

theorem ZRoom.one_at (r : ZRoom base ra a) (h : Preserved ra a s) :
    (readWords (byteView s.mem) (oneAddress base)).bytes = toLE 48 (2 ^ 384 % BlsFpNeg.modulus) := by
  have same := h.limbs _ r.src r.frozen (by exact Nat.le_refl _)
  rw [native_limbs, native_limbs] at same
  exact (congrArg (·.bytes) same).trans r.literal

theorem ZRoom.grants (r : ZRoom base ra a) (h : AtOffset base OneSite.finiteZ.offset a s) :
    DataGrants ra OneSite.finiteZ.code s ∧ DataGrants ra (zeroCode .finiteZ) (zLow s) := by
  constructor
  · apply one_grants .finiteZ base ra s h.live h.pc r.read
    simp only [OneSite.destination, h.stack]
    exact r.write 192 (by simp)
  · apply zero_grants .finiteZ ra (zLow s) h.z_low.live
    rw [h.z_low.stack]
    exact r.write 240 (by simp)

attribute [local irreducible] writeWords

theorem ZRoom.memory (r : ZRoom base ra a) (h : AtOffset base OneSite.finiteZ.offset a s) :
    byteView (zDone s).mem = zStores (byteView s.mem) (a.regs.get .rsp) (oneAddress base) := by
  have low : byteView (zLow s).mem =
      copyWords (byteView s.mem) (a.regs.get .rsp + 192#64) (oneAddress base) 6 := by
    have dst : OneSite.finiteZ.destination s = a.regs.get .rsp + 192#64 := by
      simp only [OneSite.destination, h.stack]
    have valid := slice_valid _ 192 48 r.point (by change 192 + 48 ≤ 288; decide) (by decide)
    have apart : (copiedRegion (OneSite.finiteZ.destination s) 6).Disjoint (copiedRegion (oneAddress base) 6) := by
      rw [dst]
      intro p hit
      exact r.sep p ⟨slice_inside _ 192 48 r.point (by change 192 + 48 ≤ 288; decide) (by decide) p hit.1, hit.2⟩
    have result := store_one .finiteZ base s h.live h.pc r.src (by rw [dst]; exact valid) apart
    rw [dst] at result
    exact result
  rw [zDone, zero_output .finiteZ _ h.z_low.live, low, h.z_low.stack]
  rfl

structure Projective (fast : Bool) (base : Val) (ra : Authority) (a : Cpu) (ev : List Event)
    (t : Cpu) (x z : Element) : Prop where
  path : LinkedReplay (signedFamily fast base) ra a ev t
  next : Reached fast base 0x38a ra a t
  point : readPoint (byteView t.mem) (a.regs.get .rsp) = ⟨x, z, one⟩
  sign : t.mem.readSize .q (a.regs.get .rsp + 384#64) = signValue z

theorem Signed.project (p : Signed fast base ra a ev s x z) (room : ZRoom base ra a)
    (code : CodeAuthority (instructions fast) base ra)
    (path : LinkedReplay (profileWrapperFamily fast base) ra s trail (zDone s)) :
    Projective fast base ra a (ev ++ trail) (zDone s) x z := by
  have h := p.next.cursor
  have memory := room.memory h
  refine ⟨p.path.append ((wrapper_root path).sumLeft _), ⟨h.z_done, p.next.kept.trans (preserved path),
    path.keeps_code ⟨code.code, code.separate⟩ p.next.image⟩, ?_, ?_⟩
  · rw [memory, z_point _ _ _ room.point (room.one_at p.next.kept)]
    have first := p.first
    rw [coord_zero] at first
    rw [first]
    exact congrArg (fun y => (⟨x, y, one⟩ : BlsG2Neg.Point)) p.second
  · apply Eq.trans _ p.sign
    apply outside_word _ _ _ room.slot
    intro addr inside
    rw [memory]
    apply z_untouched _ _ _ room.point
    intro hit
    exact room.apart addr ⟨inside, slice_inside _ 192 96 room.point (by change 192 + 96 ≤ 288; decide)
      (by decide) addr hit⟩

#print axioms ZRoom.one_at
#print axioms ZRoom.grants
#print axioms ZRoom.memory
#print axioms Signed.project

end Crypto.BlsG2Uncompress.X86_64
