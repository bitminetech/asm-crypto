import Proofs.BlsG1Mul.X86ADXInspectPublic

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

theorem prepared_trace_public {base : Val} {authA authB : Authority} (a b : Cpu) (i : Fin 256)
    (pcA : a.rip = base + 387#64) (pcB : b.rip = base + 387#64)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (counterA : a.regs.get .r12 = BitVec.ofNat 64 i.val)
    (counterB : b.regs.get .r12 = BitVec.ofNat 64 i.val)
    (codeA : Crypto.X86_64.FieldReplay.loaded instructions base a)
    (codeB : Crypto.X86_64.FieldReplay.loaded instructions base b)
    (authorityA : CodeAuthority instructions base authA) (authorityB : CodeAuthority instructions base authB)
    (readA : ∀ p, DataByte ⟨false,scalarLimb a i,8⟩ p → canonical p = true ∧ authA.readable p)
    (readB : ∀ p, DataByte ⟨false,scalarLimb b i,8⟩ p → canonical p = true ∧ authB.readable p)
    (selectorPC : canonical (base + 415#64) = true)
    (rightsA : SelectorRights authA a) (rightsB : SelectorRights authB b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (point : a.regs.get .rbp = b.regs.get .rbp)
    (scalar : a.regs.get .r13 = b.regs.get .r13) :
    (parentTrace inspect a ++ parentTrace maskInstructions (execute inspect a)) ++
      selectTrace (execute maskInstructions (execute inspect a)) 18 =
    (parentTrace inspect b ++ parentTrace maskInstructions (execute inspect b)) ++
      selectTrace (execute maskInstructions (execute inspect b)) 18 := by
  let x := execute maskInstructions (execute inspect a)
  let y := execute maskInstructions (execute inspect b)
  obtain ⟨pathA,pa⟩ := prepare_bit_replay i pcA liveA counterA codeA authorityA readA
  obtain ⟨pathB,pb⟩ := prepare_bit_replay i pcB liveB counterB codeB authorityB readB
  have xp : x.rip = base + 415#64 := by rw [pa.pc,pcA]; bv_omega
  have yp : y.rip = base + 415#64 := by rw [pb.pc,pcB]; bv_omega
  have xr : SelectorRights authA x := by
    refine ⟨?_,?_,?_⟩
    · intro k p; simpa only [show x.regs.get .rsp = a.regs.get .rsp from pa.stack] using rightsA.readPoint k p
    · intro k p; simpa only [show x.regs.get .rsp = a.regs.get .rsp from pa.stack] using rightsA.writePoint k p
    · intro k p; simpa only [show x.regs.get .rbp = a.regs.get .rbp from pa.point] using rightsA.readInput k p
  have yr : SelectorRights authB y := by
    refine ⟨?_,?_,?_⟩
    · intro k p; simpa only [show y.regs.get .rsp = b.regs.get .rsp from pb.stack] using rightsB.readPoint k p
    · intro k p; simpa only [show y.regs.get .rsp = b.regs.get .rsp from pb.stack] using rightsB.writePoint k p
    · intro k p; simpa only [show y.regs.get .rbp = b.regs.get .rbp from pb.point] using rightsB.readInput k p
  have first := prepare_bit_public a b i liveA liveB counterA counterB
    (readA _ ⟨0,by change 0 < 8; decide,by simp⟩).1 (readB _ ⟨0,by change 0 < 8; decide,by simp⟩).1
    (readA _ ⟨7,by change 7 < 8; decide,rfl⟩).1 (readB _ ⟨7,by change 7 < 8; decide,rfl⟩).1 (pcA.trans pcB.symm) scalar
  have second := selector_trace_public x y _ _ pa.live pb.live xp yp pa.cursor pb.cursor pa.mask pb.mask
    (xp ▸ selectorPC) (yp ▸ selectorPC)
    (pathA.keeps_code ⟨authorityA.code,authorityA.separate⟩ codeA)
    (pathB.keeps_code ⟨authorityB.code,authorityB.separate⟩ codeB)
    authorityA authorityB xr yr (pa.stack.trans (stack.trans pb.stack.symm))
    (pa.point.trans (point.trans pb.point.symm)) 18 (by decide)
  rw [first,second]

#print axioms prepared_trace_public
end Crypto.BlsG1Mul.Standard.X86_64.ADX
