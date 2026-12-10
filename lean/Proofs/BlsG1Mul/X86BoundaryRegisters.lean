import Proofs.BlsG1Mul.X86BoundaryPublic
import Proofs.BlsG1Mul.X86StandardChildCallReplay
import Proofs.BlsG1Mul.X86ADXChildCallReplay
import Proofs.BlsG1Mul.X86ChildGeometry

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

structure FinalArguments (s t : Cpu) : Prop where
  left : t.regs.get .rdi = s.regs.get .rsp
  right : t.regs.get .rsi = s.regs.get .rsp+144#64
  destination : t.regs.get .rdx = s.regs.get .rbx
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  pc : t.rip = s.rip+15#64
  live : t.ms = none
  stable : ∀ r : GPR, r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → t.regs.get r = s.regs.get r

theorem final_arguments_effect (s : Cpu) (live : s.ms = none) :
    FinalArguments s (execute finalArguments s) := by
  constructor <;> simp (config := {decide := true}) [finalArguments,execute,lea_reg,Regs.get_set_ne,
    Regs.get_set_same,live,BitVec.add_assoc]
  intro r a b c
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm c),Regs.get_set_ne _ _ _ _ (Ne.symm b),
    Regs.get_set_ne _ _ _ _ (Ne.symm a)]

theorem final_arguments_data (s : Cpu) (a : Authority) : DataGrants a finalArguments s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem final_arguments_trace (s : Cpu) (live : s.ms = none) :
    parentTrace finalArguments s =
      [(s.rip,finalArguments[0]!,[]),(s.rip+4#64,finalArguments[1]!,[]),
        (s.rip+12#64,finalArguments[2]!,[])] := by
  change [(s.rip,_,[]),((step finalArguments[0]! s).rip,_,[]),
    ((step finalArguments[1]! (step finalArguments[0]! s)).rip,_,[])] = _
  rw [show finalArguments[0]! = ⟨.lea .q .rdi (fromReg .rsp 0#64),4⟩ from rfl,
    lea_reg _ _ _ _ _ live,
    show finalArguments[1]! = ⟨.lea .q .rsi (fromReg .rsp 144#64),8⟩ from rfl,
    lea_reg _ _ _ _ _ (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

theorem final_decode : decodeAt 682 = some (callAt 682 Crypto.BlsG1MulProfileImage.x86AddDelta) := by
  rw [complete_partition.2.2.2.2.2.2,call_images.2.2]
  rfl

theorem adx_final_decode : ADX.decodeAt 682 = some (ADX.callAt 682 Crypto.BlsG1MulProfileImage.x86ADXAddDelta) := by
  rw [ADX.complete_partition.2.2.2.2.2.2,ADX.call_images.2.2]
  rfl

def finalEntry (base : Val) (s : Cpu) : Cpu :=
  called base 682 Crypto.BlsG1MulProfileImage.x86AddDelta (execute finalArguments s)

def finalHead (s : Cpu) : List Event :=
  let t := execute finalArguments s
  parentTrace finalArguments s ++ [(t.rip,callAt 682 Crypto.BlsG1MulProfileImage.x86AddDelta,[⟨true,t.regs.get .rsp-8#64,8⟩])]

theorem final_site {base : Val} {a : Authority} (s : Cpu)
    (pc : s.rip = base+667#64) (live : s.ms = none)
    (target : canonical (addBase base) = true)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (finalHead s) (finalEntry base s) := by
  let t := execute finalArguments s
  have effect := final_arguments_effect s live
  have path := fragment_replay boundary_checked.2.2.2.2.2.2.2.2.2.1 pc code rights (final_arguments_data s a) effect.live
  have here : t.rip = base+BitVec.ofNat 64 682 := by rw [effect.pc,pc]; simp only [BitVec.add_assoc]; rfl
  have child := child_call_replay t 682 Crypto.BlsG1MulProfileImage.x86AddDelta here effect.live target
    (path.keeps_code ⟨rights.code,rights.separate⟩ code) rights final_decode (by decide +kernel) (by decide)
    (fun p hit => write p (effect.stack ▸ hit))
  exact path.append child

theorem final_head_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    finalHead s = finalHead t := by
  have fs := final_arguments_effect s ls
  have ft := final_arguments_effect t lt
  unfold finalHead
  simp only [final_arguments_trace s ls,final_arguments_trace t lt,fs.pc,ft.pc,fs.stack,ft.stack,pc,sp]

theorem final_layouts (base : Val) (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Add.Standard.X86_64.stackRegion (finalEntry base s) = addStack (s.regs.get .rsp) ∧
    Crypto.BlsG1Add.Standard.X86_64.linkRegion (finalEntry base s) = callSlot (s.regs.get .rsp) ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).first = s.regs.get .rsp ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).second = s.regs.get .rsp+144#64 ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).destination = s.regs.get .rbx := by
  have a := final_arguments_effect s live
  simp only [finalEntry,called,Crypto.BlsG1Add.Standard.X86_64.stackRegion,Crypto.BlsG1Add.Standard.X86_64.linkRegion,Crypto.BlsG1Add.X86_64.layout]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,a.stack,a.left,a.right,a.destination,addStack,callSlot]
  all_goals first | rfl | bv_omega | (congr 1 <;> bv_omega)

theorem final_entry_link (base : Val) (s : Cpu) (live : s.ms = none) :
    (finalEntry base s).mem.readSize .q (Crypto.BlsG1Add.Standard.X86_64.linkRegion (finalEntry base s)).base = base+687#64 := by
  rw [(final_layouts base s live).2.1]
  simp only [callSlot,finalEntry,called,(final_arguments_effect s live).stack]
  rw [readSize_writeSize_q]

theorem final_entry_sp (base : Val) (s : Cpu) (live : s.ms = none) :
    (finalEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 := by
  simp only [finalEntry,called,Regs.get_set_same,(final_arguments_effect s live).stack]

theorem final_entry_saved (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (finalEntry base s).regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  have ne : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rsp ∧ Crypto.X86_64.savedReg j ≠ .rdi ∧
      Crypto.X86_64.savedReg j ≠ .rsi ∧ Crypto.X86_64.savedReg j ≠ .rdx := by decide +kernel
  have h := ne i
  simp only [finalEntry,called]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm h.1)]
  exact (final_arguments_effect s live).stable _ h.2.1 h.2.2.1 h.2.2.2

namespace ADX

def finalEntry (base : Val) (s : Cpu) : Cpu :=
  called base 682 Crypto.BlsG1MulProfileImage.x86ADXAddDelta (execute finalArguments s)

def finalHead (s : Cpu) : List Event :=
  let t := execute finalArguments s
  parentTrace finalArguments s ++ [(t.rip,callAt 682 Crypto.BlsG1MulProfileImage.x86ADXAddDelta,[⟨true,t.regs.get .rsp-8#64,8⟩])]

theorem final_site {base : Val} {a : Authority} (s : Cpu)
    (pc : s.rip = base+667#64) (live : s.ms = none)
    (target : canonical (addBase base) = true)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (finalHead s) (finalEntry base s) := by
  let t := execute finalArguments s
  have effect := final_arguments_effect s live
  have path := fragment_replay adx_boundary_checked.2.2.2.2.2.2.2.2.2.1 pc code rights (final_arguments_data s a) effect.live
  have here : t.rip = base+BitVec.ofNat 64 682 := by rw [effect.pc,pc]; simp only [BitVec.add_assoc]; rfl
  have child := child_call_replay t 682 Crypto.BlsG1MulProfileImage.x86ADXAddDelta here effect.live target
    (path.keeps_code ⟨rights.code,rights.separate⟩ code) rights adx_final_decode (by decide +kernel) (by decide)
    (fun p hit => write p (effect.stack ▸ hit))
  exact path.append child
theorem final_head_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    finalHead s = finalHead t := by
  have fs := final_arguments_effect s ls
  have ft := final_arguments_effect t lt
  have trace (u : Cpu) : ADX.parentTrace finalArguments u = Crypto.BlsG1Mul.Standard.X86_64.parentTrace finalArguments u := rfl
  unfold finalHead
  simp only [trace,final_arguments_trace s ls,final_arguments_trace t lt,fs.pc,ft.pc,fs.stack,ft.stack,pc,sp]

theorem final_layouts (base : Val) (s : Cpu) (live : s.ms = none) :
    Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion (finalEntry base s) = addStack (s.regs.get .rsp) ∧
    Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion (finalEntry base s) = callSlot (s.regs.get .rsp) ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).first = s.regs.get .rsp ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).second = s.regs.get .rsp+144#64 ∧
    (Crypto.BlsG1Add.X86_64.layout (finalEntry base s)).destination = s.regs.get .rbx := by
  have a := final_arguments_effect s live
  simp only [finalEntry,called,Crypto.BlsG1Add.Standard.X86_64.ADX.stackRegion,Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion,Crypto.BlsG1Add.X86_64.layout]
  simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same,a.stack,a.left,a.right,a.destination,addStack,callSlot]
  all_goals first | rfl | bv_omega | (congr 1 <;> bv_omega)

theorem final_entry_link (base : Val) (s : Cpu) (live : s.ms = none) :
    (finalEntry base s).mem.readSize .q (Crypto.BlsG1Add.Standard.X86_64.ADX.linkRegion (finalEntry base s)).base = base+687#64 := by
  rw [(final_layouts base s live).2.1]
  simp only [callSlot,finalEntry,called,(final_arguments_effect s live).stack]
  rw [readSize_writeSize_q]

theorem final_entry_sp (base : Val) (s : Cpu) (live : s.ms = none) :
    (finalEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 := by
  simp only [finalEntry,called,Regs.get_set_same,(final_arguments_effect s live).stack]

theorem final_entry_saved (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (finalEntry base s).regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
  have ne : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rsp ∧ Crypto.X86_64.savedReg j ≠ .rdi ∧
      Crypto.X86_64.savedReg j ≠ .rsi ∧ Crypto.X86_64.savedReg j ≠ .rdx := by decide +kernel
  have h := ne i
  simp only [finalEntry,called]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm h.1)]
  exact (final_arguments_effect s live).stable _ h.2.1 h.2.2.1 h.2.2.2

end ADX

#print axioms final_site
#print axioms ADX.final_site
#print axioms final_head_public
#print axioms ADX.final_head_public
#print axioms final_arguments_effect
#print axioms final_arguments_trace
#print axioms final_decode
#print axioms adx_final_decode
end Crypto.BlsG1Mul.Standard.X86_64
