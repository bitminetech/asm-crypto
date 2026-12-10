import Proofs.BlsG1Mul.X86ADXChildCallReplay

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def doubleEntry (base : Val) (s : Cpu) := called base 208 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta (execute doubleArgs s)
def addEntry (base : Val) (s : Cpu) := called base 478 Crypto.BlsG1MulProfileImage.x86ADXAddDelta (execute addArgs s)

def doubleHead (s : Cpu) : List Event :=
  let t := execute doubleArgs s
  parentTrace doubleArgs s ++
    [(t.rip, callAt 208 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta, [⟨true,t.regs.get .rsp-8#64,8⟩])]

def addHead (s : Cpu) : List Event :=
  let t := execute addArgs s
  parentTrace addArgs s ++
    [(t.rip, callAt 478 Crypto.BlsG1MulProfileImage.x86ADXAddDelta, [⟨true,t.regs.get .rsp-8#64,8⟩])]

theorem double_site {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 196#64) (live : s.ms = none)
    (target : canonical (doubleBase base) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (doubleHead s) (doubleEntry base s) ∧
      (doubleEntry base s).rip = doubleBase base ∧
      (doubleEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 ∧
      (doubleEntry base s).regs.get .rdi = s.regs.get .rsp ∧
      (doubleEntry base s).regs.get .rsi = s.regs.get .rsp+288#64 := by
  obtain ⟨path,args⟩ := double_args_replay s pc live code authority
  let t := execute doubleArgs s
  have next : t.rip = base + BitVec.ofNat 64 208 := by rw [args.pc,pc]; bv_omega
  have codeNext := path.keeps_code ⟨authority.code,authority.separate⟩ code
  have decoded : decodeAt 208 = some (callAt 208 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta) := by
    rw [complete_partition.2.2.2.2.1,call_images.1]; rfl
  have follow := child_call_replay t 208 Crypto.BlsG1MulProfileImage.x86ADXDoubleDelta next args.live target codeNext authority decoded (by decide +kernel) (by decide) (by simpa only [show t.regs.get .rsp = s.regs.get .rsp from args.stack] using write)
  refine ⟨path.append follow,rfl,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [doubleEntry,called,Regs.get_set_ne,Regs.get_set_same,args.stack,args.source,args.destination]

theorem add_site {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 458#64) (live : s.ms = none)
    (target : canonical (addBase base) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (addHead s) (addEntry base s) ∧
      (addEntry base s).rip = addBase base ∧
      (addEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 ∧
      (addEntry base s).regs.get .rdi = s.regs.get .rsp+288#64 ∧
      (addEntry base s).regs.get .rsi = s.regs.get .rsp+144#64 ∧
      (addEntry base s).regs.get .rdx = s.regs.get .rsp := by
  obtain ⟨path,args⟩ := add_args_replay s pc live code authority
  let t := execute addArgs s
  have next : t.rip = base + BitVec.ofNat 64 478 := by rw [args.pc,pc]; bv_omega
  have codeNext := path.keeps_code ⟨authority.code,authority.separate⟩ code
  have decoded : decodeAt 478 = some (callAt 478 Crypto.BlsG1MulProfileImage.x86ADXAddDelta) := by
    rw [complete_partition.2.2.2.2.2.1,call_images.2.1]; rfl
  have follow := child_call_replay t 478 Crypto.BlsG1MulProfileImage.x86ADXAddDelta next args.live target codeNext authority decoded (by decide +kernel) (by decide) (by simpa only [show t.regs.get .rsp = s.regs.get .rsp from args.stack] using write)
  refine ⟨path.append follow,rfl,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [addEntry,called,Regs.get_set_ne,Regs.get_set_same,args.stack,args.left,args.right,args.destination]

#print axioms double_site
#print axioms add_site
end Crypto.BlsG1Mul.Standard.X86_64.ADX
