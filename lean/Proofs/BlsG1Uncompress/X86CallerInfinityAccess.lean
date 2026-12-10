import Proofs.BlsG1Uncompress.X86CallerInfinityScan
import Proofs.BlsG1Uncompress.X86CallerScheduledSuccess
import Proofs.BlsG1Uncompress.X86InfinityReferenceValues

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open EthLib.Base.ByteOrder (toLE)

def infinityX (s : Cpu) := execute OneSite.infinityX.code s
def infinityY (s : Cpu) := execute OneSite.infinityY.code (infinityX s)
def infinityZ (s : Cpu) := execute zeroCode (infinityY s)
def infinityReturn (s : Cpu) := step infinityJump (infinityZ s)
def infinityReturned (s : Cpu) := execute (ReturnLane true) (infinityReturn s)

structure InfinityAccess (base : Val) (rights : Authority) (s : Cpu) : Prop where
  literal : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid
  x : (copiedRegion (s.regs.get .rbp) 6).Valid
  y : (copiedRegion (s.regs.get .rbp + 48#64) 6).Valid
  z : (copiedRegion (s.regs.get .rbp + 96#64) 6).Valid
  xLiteral : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6)
  yLiteral : (copiedRegion (s.regs.get .rbp + 48#64) 6).Disjoint (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6)
  xy : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (s.regs.get .rbp + 48#64) 6)
  xz : (copiedRegion (s.regs.get .rbp) 6).Disjoint (copiedRegion (s.regs.get .rbp + 96#64) 6)
  yz : (copiedRegion (s.regs.get .rbp + 48#64) 6).Disjoint (copiedRegion (s.regs.get .rbp + 96#64) 6)
  writeX : DataGrants rights OneSite.infinityX.code s
  writeY : DataGrants rights OneSite.infinityY.code (infinityX s)
  writeZ : DataGrants rights zeroCode (infinityY s)

theorem infinity_site_frame {base : Val} {t : Cpu}
    (pc : t.rip = base + 0x70#64) (live : t.ms = none) :
    (infinityX t).regs.get .rbp = t.regs.get .rbp ∧ (infinityX t).ms = none ∧
    (infinityX t).rip = base + BitVec.ofNat 64 OneSite.infinityY.offset ∧
    (infinityY t).regs.get .rbp = t.regs.get .rbp ∧ (infinityY t).ms = none ∧
    (infinityZ t).regs.get .rsp = t.regs.get .rsp ∧ (infinityZ t).ms = none ∧
    (infinityZ t).rip = base + 0x112#64 := by
  obtain ⟨xs, xo, xl, xp⟩ := one_replay_frame .infinityX base t live pc
  have py : (infinityX t).rip = base + BitVec.ofNat 64 OneSite.infinityY.offset := by
    change (infinityX t).rip = _ at xp
    rw [xp, pc]; simp [OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  obtain ⟨ys, yo, yl, yp⟩ := one_replay_frame .infinityY base (infinityX t) xl py
  have q : (infinityY t).rip = base + 0xe2#64 := by
    change (infinityY t).rip = _ at yp
    rw [yp, py]; simp [OneSite.target, OneSite.offset, Crypto.Poly1305.X86_64.leaWord, BitVec.add_assoc]
  have zp : (infinityZ t).rip = base + 0x112#64 := by
    have zpc : (infinityZ t).rip = (infinityY t).rip + 48#64 := zero_replay_pc _ yl
    rw [zpc, q, BitVec.add_assoc]; rfl
  exact ⟨xo, xl, py, yo.trans xo, yl, (zero_replay_frame (infinityY t) yl).1.trans (ys.trans xs),
    zero_replay_live _ yl, zp⟩

theorem caller_infinity_access {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (res : CallerResources fast base rights s) (f : BeforeInfinity s t) (pc : t.rip = base + 0x70#64) :
    InfinityAccess base (callerAuthority fast base s rights) t := by
  obtain ⟨xo, xl, xp, yo, yl, _, _, _⟩ := infinity_site_frame pc f.live
  have geom (o : Nat) : copiedRegion (t.regs.get .rbp + BitVec.ofNat 64 o) 6 =
      regionSlice (callerOutput s) o 48 := by rw [f.checkpoint.output]; rfl
  have first : copiedRegion (t.regs.get .rbp) 6 = regionSlice (callerOutput s) 0 48 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using geom 0
  have valid (o : Nat) (fits : o + 48 ≤ 144) : (regionSlice (callerOutput s) o 48).Valid :=
    regionSlice_valid _ _ _ res.outputValid fits
  have write (o : Nat) (fits : o + 48 ≤ 144) (p : Val) (held : (regionSlice (callerOutput s) o 48).Contains p) :
      canonical p = true ∧ (callerAuthority fast base s rights).writable p :=
    caller_write res p (Or.inr (regionSlice_inside _ _ _ res.outputValid fits p held))
  have apart (o : Nat) (fits : o + 48 ≤ 144) :
      (regionSlice (callerOutput s) o 48).Disjoint (linkedLiteral fast base .one) :=
    fun p h => res.separate p (Or.inr (regionSlice_inside _ _ _ res.outputValid fits p h.1))
      (Or.inr (Or.inr (Or.inr ⟨.one, h.2⟩)))
  have lit := res.image.literalValid .one
  have fetch (i : Nat) (fits : i < 6) (p : Val) (held : Crypto.X86_64.DataByte
      ⟨false, (base + BitVec.ofNat 64 x86OneDelta) + BitVec.ofNat 64 (8 * i), 8⟩ p) :
      canonical p = true ∧ (callerAuthority fast base s rights).readable p :=
    caller_literal_read res .one p (copy_region_byte lit fits held)
  have vx : (copiedRegion (t.regs.get .rbp) 6).Valid := by rw [first]; exact valid 0 (by decide)
  have vy : (copiedRegion (t.regs.get .rbp + 48#64) 6).Valid := by rw [geom 48]; exact valid 48 (by decide)
  have vz : (copiedRegion (t.regs.get .rbp + 96#64) 6).Valid := by rw [geom 96]; exact valid 96 (by decide)
  refine ⟨lit, vx, vy, vz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [first]; exact apart 0 (by decide)
  · rw [geom 48]; exact apart 48 (by decide)
  · rw [first, geom 48]; exact regionSlices_disjoint _ 0 48 48 48 res.outputValid (by decide) (by change _ ≤ 144; decide)
  · rw [first, geom 96]; exact regionSlices_disjoint _ 0 48 96 48 res.outputValid (by decide) (by change _ ≤ 144; decide)
  · rw [geom 48, geom 96]; exact regionSlices_disjoint _ 48 48 96 48 res.outputValid (by decide) (by change _ ≤ 144; decide)
  · apply one_grants .infinityX base _ t f.live pc fetch
    intro i fits p hit
    have h : (copiedRegion (t.regs.get .rbp) 6).Contains p :=
      copy_region_byte vx fits hit
    exact write 0 (by decide) p (first ▸ h)
  · apply one_grants .infinityY base _ (infinityX t) xl xp fetch
    intro i fits p hit
    change Crypto.X86_64.DataByte ⟨true, (infinityX t).regs.get .rbp + 48#64 + _, 8⟩ p at hit
    rw [xo] at hit
    have h : (copiedRegion (t.regs.get .rbp + 48#64) 6).Contains p :=
      copy_region_byte vy fits hit
    exact write 48 (by decide) p (geom 48 ▸ h)
  · apply zero_grants _ (infinityY t) yl
    intro i fits p hit
    rw [yo] at hit
    have h : (copiedRegion (t.regs.get .rbp + 96#64) 6).Contains p :=
      copy_region_byte vz fits hit
    exact write 96 (by decide) p (geom 96 ▸ h)

end Crypto.BlsG1Uncompress.X86_64

