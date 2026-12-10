import Proofs.BlsG1Mul.X86BoundaryInfinity
import Proofs.BlsG1Mul.X86InfinityTrace

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.X86_64 (ReadWord WriteWord clearEax)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

theorem boundary_one_public {base : Val} {s t : Cpu} (site : InfinitySite) (upper : Bool)
    (pcS : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site upper))
    (pcT : t.rip = base+BitVec.ofNat 64 (boundaryOnePC site upper))
    (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site+(if upper then 48#64 else 0#64))
    (valid : (pointRegion dst).Valid) (apart : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩) :
    parentTrace (boundaryOne site upper) s = parentTrace (boundaryOne site upper) t := by
  let x := execute (boundaryOneSetup site upper) s
  let y := execute (boundaryOneSetup site upper) t
  have sx := boundary_one_setup base s site upper ls pcS
  have sy := boundary_one_setup base t site upper lt pcT
  have code (u : Cpu) (live : u.ms = none) :
      parentTrace (boundaryOneSetup site upper) u =
        [(u.rip,(boundaryOneSetup site upper)[0]!,[]),(u.rip+7#64,(boundaryOneSetup site upper)[1]!,[])] := by
    cases site <;> cases upper <;>
      simp (config := {decide := true}) [boundaryOneSetup,parentTrace,observes_eq,
        Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
        step,Cpu.stopped,live,Cpu.setRip,Cpu.setReg]
  have ppX : (⟨x.regs.get .rcx,48⟩ : Region).Valid := by rw [sx.1]; exact pool
  have ppY : (⟨y.regs.get .rcx,48⟩ : Region).Valid := by rw [sy.1]; exact pool
  have dpX : (pointRegion (x.regs.get .rdx)).Valid := by rw [sx.2.1,← destination]; exact valid
  have dpY : (pointRegion (y.regs.get .rdx)).Valid := by rw [sy.2.1,← sp,← destination]; exact valid
  have apX : (pointRegion (x.regs.get .rdx)).Disjoint ⟨x.regs.get .rcx,48⟩ := by
    rw [sx.1,sx.2.1,← destination]; exact apart
  have apY : (pointRegion (y.regs.get .rdx)).Disjoint ⟨y.regs.get .rcx,48⟩ := by
    rw [sy.1,sy.2.1,← sp,← destination]; exact apart
  have xp : x.rip = y.rip := by rw [sx.2.2.1,sy.2.2.1,pcS,pcT]
  have d : x.regs.get .rdx = y.regs.get .rdx := by rw [sx.2.1,sy.2.1,sp]
  have rest := copy_one_public sx.2.2.2.2.1 sy.2.2.2.2.1 ppX ppY dpX dpY apX apY xp (sx.1.trans sy.1.symm) d 6 (by decide)
  rw [boundaryOne,parent_trace_append,parent_trace_append,code s ls,code t lt,pcS,pcT,rest]

theorem boundary_zero_public {a b : Authority} {s t : Cpu} (site : InfinitySite)
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (write : ∀ i : Fin 18, WriteWord a (s.regs.get .rsp+boundaryDestination site+BitVec.ofNat 64 (8 * (i.val : Nat))))
    (write' : ∀ i : Fin 18, WriteWord b (t.regs.get .rsp+boundaryDestination site+BitVec.ofNat 64 (8 * (i.val : Nat)))) :
    parentTrace (boundaryZero site) s = parentTrace (boundaryZero site) t := by
  let x := execute (boundaryZeroSetup site) s
  let y := execute (boundaryZeroSetup site) t
  let dst := s.regs.get .rsp+boundaryDestination site
  have sx := boundary_zero_setup s site ls
  have sy := boundary_zero_setup t site lt
  have code (u : Cpu) (live : u.ms = none) :
      parentTrace (boundaryZeroSetup site) u =
        [(u.rip,(boundaryZeroSetup site)[0]!,[]),(u.rip+(boundaryZeroBytes site-2#64),clearEax,[])] := by
    cases site
    · change [(u.rip,_,[]),((step ⟨.lea .q .rcx (Crypto.ChaCha20.X86_64.fromReg .rsp 96#64),5⟩ u).rip,_,[])] = _
      rw [lea_reg _ _ _ _ _ live]
      rfl
    · change [(u.rip,_,[]),((step ⟨.lea .q .rcx (Crypto.ChaCha20.X86_64.fromReg .rsp 240#64),8⟩ u).rip,_,[])] = _
      rw [lea_reg _ _ _ _ _ live]
      rfl
  have cx : x.regs.get .rcx = dst+96#64 := sx.1
  have cy : y.regs.get .rcx = dst+96#64 := by rw [sy.1]; simp only [dst,sp]
  have xp : x.rip = y.rip := by rw [sx.2.2.1,sy.2.2.1,pc]
  have rest := zeros_public dst sx.2.2.2.2.1 sy.2.2.2.2.1 sx.2.1 sy.2.1 cx cy
    write (fun i => by simpa only [dst,sp] using write' i) xp 6 (by decide)
  rw [boundaryZero,parent_trace_append,parent_trace_append,code s ls,code t lt,pc,rest]

theorem boundary_infinity_public {base : Val} {a b : Authority} {s t : Cpu}
    (site : InfinitySite)
    (pcS : s.rip = base+BitVec.ofNat 64 (boundaryOnePC site false))
    (pcT : t.rip = base+BitVec.ofNat 64 (boundaryOnePC site false))
    (ls : s.ms = none) (lt : t.ms = none) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : (⟨oneLiteral base,48⟩ : Region).Valid)
    {dst : Val} (destination : dst = s.regs.get .rsp+boundaryDestination site)
    (lo : (pointRegion dst).Valid) (hi : (pointRegion (dst+48#64)).Valid)
    (loAway : (pointRegion dst).Disjoint ⟨oneLiteral base,48⟩)
    (hiAway : (pointRegion (dst+48#64)).Disjoint ⟨oneLiteral base,48⟩)
    (readS : ∀ i : Fin 6, ReadWord a (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
    (readT : ∀ i : Fin 6, ReadWord b (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
    (writeS : ∀ i : Fin 18, WriteWord a (dst+BitVec.ofNat 64 (8*(i.val : Nat))))
    (writeT : ∀ i : Fin 18, WriteWord b (dst+BitVec.ofNat 64 (8*(i.val : Nat)))) :
    parentTrace (boundaryInfinityCode site) s = parentTrace (boundaryInfinityCode site) t := by
  let dstAt (upper : Bool) := dst+(if upper then 48#64 else 0#64)
  have grants {u : Cpu} {auth : Authority} (upper : Bool) (spU : u.regs.get .rsp = s.regs.get .rsp)
      (live : u.ms = none) (pc : u.rip = base+BitVec.ofNat 64 (boundaryOnePC site upper))
      (rd : ∀ i : Fin 6, ReadWord auth (oneLiteral base+BitVec.ofNat 64 (8*(i.val : Nat))))
      (wr : ∀ i : Fin 18, WriteWord auth (dst+BitVec.ofNat 64 (8*(i.val : Nat)))) :
      let v := execute (boundaryOne site upper) u
      v.ms = none ∧ v.regs.get .rsp = s.regs.get .rsp ∧
        v.rip = base+BitVec.ofNat 64 (if upper then boundaryZeroPC site else boundaryOnePC site true) := by
    have setup := boundary_one_setup base u site upper live pc
    have atU : dstAt upper = u.regs.get .rsp+boundaryDestination site+(if upper then 48#64 else 0#64) := by
      rw [spU,← destination]
    have valid : (pointRegion (dstAt upper)).Valid := by
      cases upper
      · simpa [dstAt] using lo
      · simpa [dstAt] using hi
    have apart : (pointRegion (dstAt upper)).Disjoint ⟨oneLiteral base,48⟩ := by
      cases upper
      · simpa [dstAt] using loAway
      · simpa [dstAt] using hiAway
    have writes (i : Fin 6) : WriteWord auth (dstAt upper+BitVec.ofNat 64 (8*(i.val : Nat))) := by
      cases upper
      · simpa [dstAt] using wr ⟨i.val,by have := i.isLt; omega⟩
      · let j : Fin 18 := ⟨i.val+6,by have := i.isLt; omega⟩
        have shifted : dstAt true+BitVec.ofNat 64 (8*(i.val : Nat)) =
            dst+BitVec.ofNat 64 (8*(j.val : Nat)) := by
          change dst+48#64+BitVec.ofNat 64 (8*(i.val : Nat)) = _
          rw [BitVec.add_assoc,← BitVec.ofNat_add]
          congr 2
          simp only [j]
          omega
        rw [shifted]
        exact wr j
    have f := (boundary_one_data base auth u site upper live pc pool atU valid apart rd writes).2
    refine ⟨f.live,(f.stable .rsp (by decide)).trans
      ((setup.2.2.2.2.2 .rsp (by decide) (by decide)).trans spU),?_⟩
    rw [f.pc,setup.2.2.1,pc]
    cases upper <;> cases site <;> simp only [BitVec.add_assoc] <;> rfl
  have fs := grants false rfl ls pcS readS writeS
  have ft := grants false sp.symm lt pcT readT writeT
  have gs := grants true fs.2.1 fs.1 fs.2.2 readS writeS
  have gt := grants true ft.2.1 ft.1 ft.2.2 readT writeT
  have first := boundary_one_public site false pcS pcT ls lt sp pool
    (show dst = _ by simpa using destination) lo loAway
  have second := boundary_one_public site true fs.2.2 ft.2.2 fs.1 ft.1 (fs.2.1.trans ft.2.1.symm) pool
    (show dst+48#64 = _ by rw [fs.2.1,← destination]; rfl) hi hiAway
  have last := boundary_zero_public (a := a) (b := b) site (gs.2.2.trans gt.2.2.symm) gs.1 gt.1
    (gs.2.1.trans gt.2.1.symm)
    (fun i => by simpa only [gs.2.1,← destination] using writeS i)
    (fun i => by simpa only [gt.2.1,← destination] using writeT i)
  simp only [boundaryInfinityCode,parent_trace_append,Crypto.Poly1305.X86_64.execute_append,first,second,last]

#print axioms boundary_infinity_public
#print axioms boundary_one_public
#print axioms boundary_zero_public
end Crypto.BlsG1Mul.Standard.X86_64
