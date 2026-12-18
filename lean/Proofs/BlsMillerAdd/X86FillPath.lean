import Proofs.BlsMillerAdd.X86Fill

set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 2500000

namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapperEvents)
open Crypto.BlsG2Add.X86_64 (selectorGrants selector_grants_append selector_events_append
  CanWriteQ CanReadQ copy_iterations_data)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsMiller.X86_64 (Path wrapper_replay oneRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsMiller (Layout)
variable [FeatureProfile] {start other s t : Cpu} {a b : Authority} {l : Layout} {own : Nat}

theorem fill_split : fillZ hasADX = realCode hasADX ++ zeroWords 240#64 7 6 := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> rfl

theorem Ready.pool (r : Ready start a l own s 326) :
    Pool (byteView s.mem) (l.work + 192#64) (constant hasADX start.rip) :=
  (r.ctx.one rfl).pool r.ctx.bounds.space

theorem Ready.write_z (r : Ready start a l own s 326) (off : Nat) (fit : off + 8 ≤ 96) :
    CanWriteQ a (l.work + 192#64 + BitVec.ofNat 64 off) := by
  intro addr hit
  obtain ⟨j,small,rfl⟩ := hit
  change j < 8 at small
  have v := r.ctx.bounds.space.valid
  rw [BitVec.add_assoc (l.work + 192#64),← BitVec.ofNat_add]
  exact r.ctx.memory.write_slot (k:=.w2) (by
    change 192 + 96 ≤ if l.addition then 672 else 768
    split <;> decide) (by decide) _ (caller_region_contains_offset _ (z_region v).1 _
      (by change off + j < 96; omega))

theorem fill_grants (r : Ready start a l own s 326) : DataGrants a (fillZ hasADX) s := by
  apply (transfer_checked checked_fill s a).2
  rw [fill_split,selector_grants_append]
  constructor
  · rw [realCode,selector_grants_append]
    refine ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
    let u := preparedOne hasADX 326 192#64 s
    have init := copy_prefix hasADX 326 192#64 s r.live
    have live : u.ms = none := by rw [show u = _ from init]; exact r.live
    have dst : u.regs.get .rdx = l.work + 192#64 := by
      rw [show u = _ from init,Regs.get_set_same,r.pointers.work]
    have src : u.regs.get .rcx = (oneRegion start).base := by
      rw [show u = _ from init,Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .rcx by decide),
        Regs.get_set_same,r.pc]
      cases mode : hasADX <;> simp [oneRegion,oneOffset,mode,Image.x86OneDelta,
        Image.x86ADXOneDelta,BitVec.add_assoc]
    apply copy_iterations_data a u live _ _ 6 (by decide)
    · intro i
      rw [src]
      intro p hit
      obtain ⟨j,small,rfl⟩ := hit
      change j < 8 at small
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact r.ctx.readOne rfl _ (caller_region_contains_offset _ (r.ctx.one rfl).valid _
        (by change 8 * i.val + j < 48; omega))
    · intro i
      rw [dst]
      exact r.write_z _ (by omega)
  · obtain ⟨_,ptr,_,live⟩ := real_effect hasADX r.pointers (base:=start.rip) r.pc r.live r.pool
    apply fill_zero_data a _ _ _ _ live
    intro i fit
    rw [ptr.work,show l.work + 240#64 = l.work + 192#64 + 48#64 by bv_omega,
      BitVec.add_assoc (l.work + 192#64),← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
    exact r.write_z _ (by omega)

def fillEvents (s : Cpu) := wrapperEvents (fillZ hasADX) s

theorem fill_public (pc : start.rip = other.rip)
    (r : Ready start a l own s 326) (q : Ready other b l own t 326) :
    fillEvents s = fillEvents t := by
  have pos : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  obtain ⟨_,x,u,ls⟩ := real_effect hasADX r.pointers (base:=start.rip) r.pc r.live r.pool
  obtain ⟨_,y,v,lt⟩ := real_effect hasADX q.pointers (base:=other.rip) q.pc q.live q.pool
  rw [fillEvents,fillEvents,(transfer_checked checked_fill s a).1,(transfer_checked checked_fill t b).1,
    fill_split,selector_events_append,selector_events_append,
    real_public hasADX r.live q.live pos (r.pointers.work.trans q.pointers.work.symm),
    zero_public 240#64 7 6 ls lt (by rw [u,v,pc]) (x.work.trans y.work.symm)]

theorem fill_path (r : Ready start a l own s 326) :
    Path true start a s (fillEvents s) (afterOne hasADX s) ∧
    Ready start a l own (afterOne hasADX s) 437 ∧ (fillEvents s).length = (fillZ hasADX).length := by
  obtain ⟨effect,ptr,pc,live⟩ := one_effect hasADX r.pointers (base:=start.rip) r.pc r.live r.pool
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay checked_fill r.pc (r.ctx.code (.piece .main ()))
    (r.ctx.codeRights (.piece .main ())) (fill_grants r) live
  refine ⟨?_,⟨?_,r.aligned,ptr,pc,live⟩,len⟩
  · rw [← List.append_nil (fillEvents s)]
    exact Path.piece .main run (.nil _)
  · apply r.ctx.advance
    intro p no
    apply effect.frame
    intro hit
    have space := r.ctx.bounds.space
    exact no (space.owned_bank (b:=.work) (by decide) p
      (staged_inside space.valid true p ((z_region space.valid).2.2 p hit)))

#print axioms fill_split
#print axioms Ready.pool
#print axioms Ready.write_z
#print axioms fill_grants
#print axioms fill_public
#print axioms fill_path

end Crypto.BlsMillerAdd.X86_64
