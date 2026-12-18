import Proofs.BlsMillerDouble.X86Frame
import Proofs.BlsMillerDouble.X86Copy

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2900000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG2Double.X86_64 (FeatureProfile wrapperEvents wrapper_events_append)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.X86_64 (Path Context checkFragment wrapper_replay)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_word)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

private theorem word_grants (s : Cpu) (a : Authority) (live : s.ms = none)
    (read : ∀ i < 8, canonical (src s + BitVec.ofNat 64 i) = true ∧ a.readable (src s + BitVec.ofNat 64 i))
    (write : ∀ i < 8, canonical (dst s + BitVec.ofNat 64 i) = true ∧ a.writable (dst s + BitVec.ofNat 64 i)) :
    DataGrants a BlsFp12Conjugate.X86_64.copyWord s := by
  simp only [BlsFp12Conjugate.X86_64.copyWord, DataGrants]
  refine ⟨⟨[⟨false, src s, 8⟩], ?_, ?_⟩, ⟨⟨[⟨true, dst s, 8⟩], ?_, ?_⟩,
    ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩
  · simp [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, src]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact read _ within
  · rw [step_mov_reg_mem .q .rax _ live rfl]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg, dst, Regs.get_set_ne]
  · rintro access belongs p hit
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, within, rfl⟩ := hit
    exact write _ within


private theorem word_public (s t : Cpu) (live : s.ms = none) (run : t.ms = none)
    (pc : s.rip = t.rip) (x : src s = src t) (y : dst s = dst t) :
    wrapperEvents BlsFp12Conjugate.X86_64.copyWord s = wrapperEvents BlsFp12Conjugate.X86_64.copyWord t := by
  have shape (q : Cpu) (live : q.ms = none) :
      wrapperEvents BlsFp12Conjugate.X86_64.copyWord q =
        [(q.rip,BlsFp12Conjugate.X86_64.copyWord[0]!,[⟨false,src q,8⟩]),(q.rip+3#64,BlsFp12Conjugate.X86_64.copyWord[1]!,[⟨true,dst q,8⟩]),
         (q.rip+3#64+3#64,BlsFp12Conjugate.X86_64.copyWord[2]!,[]),(q.rip+3#64+3#64+4#64,BlsFp12Conjugate.X86_64.copyWord[3]!,[])] := by
    simp only [BlsFp12Conjugate.X86_64.copyWord,wrapperEvents]
    rw [step_mov_reg_mem .q .rax _ live rfl,step_mov_mem_reg .q _ .rax (by exact live) rfl,
      lea_reg _ .rcx .rcx 8 4 (by exact live)]
    simp (config := {decide := true}) [Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr,Ea.offset,fromReg,src,dst,Regs.get_set_ne]
  rw [shape s live,shape t run,pc,x,y]

variable [FeatureProfile]

private theorem words_public (n : Nat) (s t : Cpu) (live : s.ms = none) (run : t.ms = none)
    (pc : s.rip = t.rip) (x : src s = src t) (y : dst s = dst t) :
    wrapperEvents (List.replicate n BlsFp12Conjugate.X86_64.copyWord).flatten s =
      wrapperEvents (List.replicate n BlsFp12Conjugate.X86_64.copyWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,wrapper_events_append,wrapper_events_append,
      word_public s t live run pc x y]
    obtain ⟨_,xs,ys,ps,ls,_⟩ := copy_word s live
    obtain ⟨_,xt,yt,pt,lt,_⟩ := copy_word t run
    refine congrArg (_ ++ ·) (ih _ _ ls lt (ps.trans (by rw [pt,pc])) ?_ ?_)
    · exact xs.trans ((congrArg (· + 8#64) x).trans xt.symm)
    · exact ys.trans ((congrArg (· + 8#64) y).trans yt.symm)

variable {start other s t : Cpu} {a b : Authority} {l : Layout} {own : Nat}

theorem z_public (pc : start.rip = other.rip) (r : Ready start a l own s 781)
    (q : Ready other b l own t 781) : wrapperEvents copyZ s = wrapperEvents copyZ t := by
  have eq : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  obtain ⟨x,y,_,ls,ps,_⟩ := copy_setup r.pointers r.live
  obtain ⟨u,v,_,lt,pt,_⟩ := copy_setup q.pointers q.live
  have args : wrapperEvents copyArgs s = wrapperEvents copyArgs t := by
    simp only [copyArgs,wrapperEvents,lea_reg _ _ _ _ _ r.live,lea_reg _ _ _ _ _ q.live,eq]
    rfl
  change wrapperEvents (copyArgs ++ (List.replicate 12 BlsFp12Conjugate.X86_64.copyWord).flatten) s = wrapperEvents (copyArgs ++ (List.replicate 12 BlsFp12Conjugate.X86_64.copyWord).flatten) t
  rw [wrapper_events_append,wrapper_events_append,args,words_public 12 _ _ ls lt
    (by rw [ps,pt,eq]) (x.trans u.symm) (y.trans v.symm)]

theorem z_permissions (r : Ready start a l own s 781) : DataGrants a copyZ s := by
  have b := r.ctx.bounds
  have v := b.space.valid
  have dbl : l.addition = false := b.kind
  have w : l.fits .w7 := by
    change 672 + 96 ≤ if l.addition then 672 else 768
    rw [dbl]; decide
  have z : l.fits .z := by change 192 + 96 ≤ 288; decide
  obtain ⟨source,target,apart⟩ := copy_regions v dbl
  obtain ⟨x,y,_,live,_⟩ := copy_setup r.pointers r.live
  have ready (n : Nat) (fits : n ≤ 12) :
      DataGrants a (List.replicate n BlsFp12Conjugate.X86_64.copyWord).flatten (execute copyArgs s) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      have effect := copy_prefix_z _ live (by rw [y]; exact target) (by rw [x]; exact source)
        (.inr (by rw [x,y]; exact apart)) n (by omega)
      simp only [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
        data_grants_append]
      refine ⟨ih (by omega), word_grants _ a effect.live ?_ ?_⟩
      · intro i within
        rw [effect.source,x,BitVec.add_assoc,← BitVec.ofNat_add]
        exact r.ctx.memory.read_slot w (by decide) _ (caller_region_contains_offset _ source _
          (by change 8 * n + i < 96; omega))
      · intro i within
        rw [effect.target,y,BitVec.add_assoc,← BitVec.ofNat_add]
        exact r.ctx.memory.write_slot z (by decide) _ (caller_region_contains_offset _ target _
          (by change 8 * n + i < 96; omega))
  change DataGrants a (copyArgs ++ (List.replicate 12 BlsFp12Conjugate.X86_64.copyWord).flatten) s
  rw [data_grants_append]
  exact ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,ready 12 (by decide)⟩

theorem z_checked : checkFragment false 781 copyZ = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem z_path (r : Ready start a l own s 781) :
    let u := execute copyZ s
    Path false start a s (wrapperEvents copyZ s) u ∧
    Finish l false (byteView s.mem) (byteView u.mem) ∧ u.rip = start.rip + 963#64 ∧
    u.regs.get .rsp = l.work ∧ u.ms = none ∧ (wrapperEvents copyZ s).length = copyZ.length := by
  obtain ⟨effect,pc,sp,live⟩ := copy_effect_z r.ctx.bounds.space.valid r.ctx.bounds.kind r.pointers r.live
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay z_checked r.pc
    (r.ctx.code (.piece .main ())) (r.ctx.codeRights (.piece .main ())) (z_permissions r) live
  refine ⟨?_,effect,?_,sp.trans r.pointers.sp,live,len⟩
  · rw [← List.append_nil (wrapperEvents copyZ s)]
    exact Path.piece .main run (.nil _)
  · rw [pc,r.pc,BitVec.add_assoc]; rfl

#print axioms z_public
#print axioms z_permissions
#print axioms z_checked
#print axioms z_path

end Crypto.BlsMillerDouble.X86_64
