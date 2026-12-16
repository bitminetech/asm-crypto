import Proofs.BlsG2Mul.X86StandardChildCallReplay

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

def finalArgs := span 277 3
def argsFinal : List Instr := [⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩,
  ⟨.lea .q .rsi (fromReg .rsp 288#64),8⟩,
  ⟨.lea .q .rdx (fromReg .rbx 0#64),3⟩]

theorem args_final : finalArgs = argsFinal := by decide +kernel
theorem final_checked : checkFragment 1065 finalArgs = true := by decide +kernel

structure FinalArgs (s t : Cpu) : Prop where
  left : t.regs.get .rdi = s.regs.get .rsp
  right : t.regs.get .rsi = s.regs.get .rsp + 288#64
  destination : t.regs.get .rdx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 15#64
  live : t.ms = none

theorem final_args_effect (s : Cpu) (live : s.ms = none) : FinalArgs s (execute finalArgs s) := by
  rw [args_final]
  constructor <;> simp (config := {decide := true}) [argsFinal,execute,lea_reg,Regs.get_set_ne,
    Regs.get_set_same,live,BitVec.add_assoc]

theorem final_args_replay {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 1065#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth) :
    LinkedReplay (family base) auth s (parentTrace finalArgs s) (execute finalArgs s) ∧
      FinalArgs s (execute finalArgs s) := by
  have effect := final_args_effect s live
  refine ⟨fragment_replay final_checked pc code authority ?_ effect.live,effect⟩
  rw [args_final]
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

def finalEntry (base : Val) (s : Cpu) := called base 1080 Crypto.BlsG2MulProfileImage.x86AddDelta (execute finalArgs s)

def finalHead (s : Cpu) : List Event :=
  let t := execute finalArgs s
  parentTrace finalArgs s ++
    [(t.rip, callAt 1080 Crypto.BlsG2MulProfileImage.x86AddDelta, [⟨true,t.regs.get .rsp-8#64,8⟩])]

theorem final_site {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 1065#64) (live : s.ms = none)
    (target : canonical (addBase base) = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (finalHead s) (finalEntry base s) ∧
      (finalEntry base s).rip = addBase base ∧
      (finalEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 ∧
      (finalEntry base s).regs.get .rdi = s.regs.get .rsp ∧
      (finalEntry base s).regs.get .rsi = s.regs.get .rsp+288#64 ∧
      (finalEntry base s).regs.get .rdx = s.regs.get .rbx := by
  obtain ⟨path,args⟩ := final_args_replay s pc live code authority
  let t := execute finalArgs s
  have next : t.rip = base + BitVec.ofNat 64 1080 := by rw [args.pc,pc]; bv_omega
  have codeNext := path.keeps_code ⟨authority.code,authority.separate⟩ code
  have decoded : decodeAt 1080 = some (callAt 1080 Crypto.BlsG2MulProfileImage.x86AddDelta) := by
    decide +kernel
  have follow := child_call_replay t 1080 Crypto.BlsG2MulProfileImage.x86AddDelta next args.live target codeNext authority decoded (by decide +kernel) (by decide) (by simpa only [show t.regs.get .rsp = s.regs.get .rsp from args.stack] using write)
  refine ⟨path.append follow,rfl,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [finalEntry,called,Regs.get_set_ne,Regs.get_set_same,args.stack,args.left,args.right,args.destination]


#print axioms final_site
end Crypto.BlsG2Mul.Standard.X86_64
