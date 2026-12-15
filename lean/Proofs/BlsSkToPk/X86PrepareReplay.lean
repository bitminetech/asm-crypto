import Proofs.BlsSkToPk.X86SetupEvents

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace copy_one_grants copy_one_public)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def generatorTrace (s : Cpu) :=
  parentTrace generatorSetup s ++ parentTrace generatorCopy (execute generatorSetup s)
def oneTrace (s : Cpu) :=
  parentTrace oneSetup s ++ parentTrace oneCopy (execute oneSetup s)
def prepareTrace (s : Cpu) :=
  generatorTrace s ++ oneTrace (generatorDone s) ++ parentTrace mulArgs (oneDone (generatorDone s))

variable {a : Authority} {s t : Cpu} {base : Val}

theorem generator_path (live : s.ms = none) (site : s.rip = base+44#64) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a)
    (g : WordGrants a (base+39320#64) (s.regs.get .rsp+32#64) 12)
    (done : (generatorDone s).ms = none) :
    Both base a s (generatorTrace s) (generatorDone s) := by
  obtain ⟨src,dst,_,_,pc,l,_⟩ := generator_start s live
  have head := fragment_replay fragments.2.2.2.1 site code rights (generatorSetup_grants _ _) l
  have data : DataGrants a generatorCopy (execute generatorSetup s) := by
    rw [copy_bytes.1]
    apply (xy_permissions 12 _ a l _).1
    rw [src,dst,site,BitVec.add_assoc]
    exact g
  have pos : (execute generatorSetup s).rip = base + 60#64 := by rw [pc,site,BitVec.add_assoc];rfl
  have tail := fragment_replay fragments.2.2.2.2.1 pos
    (head.keeps_code ⟨rights.code,rights.separate⟩ code) rights data done
  exact Both.main (head.append tail)

structure OneStart (base : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base+228#64
  src : (⟨base+38888#64,48⟩ : Region).Valid
  dst : (⟨s.regs.get .rsp+128#64,144⟩ : Region).Valid
  sep : (⟨s.regs.get .rsp+128#64,144⟩ : Region).Disjoint ⟨base+38888#64,48⟩

theorem one_path (h : OneStart base s) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a)
    (g : WordGrants a (base+38888#64) (s.regs.get .rsp+128#64) 6)
    (done : (oneDone s).ms = none) : Both base a s (oneTrace s) (oneDone s) := by
  obtain ⟨src,dst,_,_,pc,l,_⟩ := one_start s h.live
  have head := fragment_replay fragments.2.2.2.2.2.1 h.pc code rights (oneSetup_grants _ _) l
  have pool : (execute oneSetup s).regs.get .rcx = base+38888#64 := by rw [src,h.pc,BitVec.add_assoc];rfl
  have data : DataGrants a oneCopy (execute oneSetup s) := by
    rw [copy_bytes.2]
    exact copy_one_grants _ _ l (by rw [pool];exact h.src) (by rw [dst];exact h.dst)
      (by rw [pool,dst];exact h.sep) (by rw [pool];exact fun i => (g i.val i.isLt).1)
      (by rw [dst];exact fun i => (g i.val i.isLt).2) 6 (by decide)
  have pos : (execute oneSetup s).rip = base + 243#64 := by rw [pc,h.pc,BitVec.add_assoc];rfl
  have tail := fragment_replay fragments.2.2.2.2.2.2.1 pos
    (head.keeps_code ⟨rights.code,rights.separate⟩ code) rights data done
  exact Both.main (head.append tail)

structure Starts (base : Val) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base+44#64
  placement : Placement (s.regs.get .rsp) (base+39320#64) (base+38888#64)

theorem Starts.after (h : Starts base s) :
    OneStart base (generatorDone s) ∧ (generatorDone s).regs.get .rsp = s.regs.get .rsp ∧
    (oneDone (generatorDone s)).ms = none ∧ (oneDone (generatorDone s)).rip = base+289#64 := by
  have c := h.placement
  have x := c.part 32 96 (by decide) (by decide)
  have y := c.part 128 144 (by decide) (by decide)
  obtain ⟨_,sp,l,p,_⟩ := generator_done s base h.live h.pc c.generator x.1
    (fun v hit => c.awayGenerator v ⟨x.2 v hit.2,hit.1⟩)
  have next : OneStart base (generatorDone s) :=
    ⟨l,p,c.oneValid,by rw [sp];exact y.1,
     by rw [sp];exact fun v hit => c.awayOne v ⟨y.2 v hit.1,hit.2⟩⟩
  obtain ⟨_,_,l',p',_⟩ := one_done _ _ next.live next.pc next.src next.dst next.sep
  exact ⟨next,sp,l',p'⟩

theorem prepare_path (h : Starts base s) (code : loaded instructions base s)
    (rights : CodeAuthority instructions base a)
    (g : WordGrants a (base+39320#64) (s.regs.get .rsp+32#64) 12)
    (z : WordGrants a (base+38888#64) (s.regs.get .rsp+128#64) 6) :
    Both base a s (prepareTrace s) (prepared s) := by
  obtain ⟨u,sp,l,p⟩ := h.after
  have first := generator_path h.live h.pc code rights g u.live
  have second := one_path u ((first.standard s).keeps_code ⟨rights.code,rights.separate⟩ code)
    rights (by rw [sp];exact z) l
  have both := first.append second
  have tail := fragment_replay fragments.2.2.2.2.2.2.2.1 p
    ((both.standard s).keeps_code ⟨rights.code,rights.separate⟩ code) rights (mulArgs_grants _ _)
    (prepare s base h.live h.pc h.placement).live
  exact both.append (Both.main tail)

end Crypto.BlsSkToPk.X86_64
