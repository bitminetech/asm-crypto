import Proofs.BlsG2Mul.X86StandardChildSites
import Proofs.BlsG2Mul.X86StandardFinalSite

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 700000

theorem double_head_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    doubleHead s = doubleHead t := by
  have fs := double_args_effect s ls
  have ft := double_args_effect t lt
  have trace (s : Cpu) (ls : s.ms = none) :
      parentTrace doubleArgs s = [(s.rip,argsDouble[0]!,[]),(s.rip+4#64,argsDouble[1]!,[])] := by
    rw [argument_images.1]
    change [(s.rip,argsDouble[0]!,[]),((step argsDouble[0]! s).rip,argsDouble[1]!,[])] = _
    have first : argsDouble[0]! = ⟨.lea .q .rdi (Crypto.ChaCha20.X86_64.fromReg .rsp 0#64),4⟩ := rfl
    rw [first,lea_reg _ _ _ _ _ ls]
  unfold doubleHead
  simp only [trace s ls,trace t lt, fs.pc,ft.pc,fs.stack,ft.stack,pc,sp]

theorem add_head_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    addHead s = addHead t := by
  have fs := add_args_effect s ls
  have ft := add_args_effect t lt
  have trace (s : Cpu) (ls : s.ms = none) :
      parentTrace addArgs s = [(s.rip,argsAdd[0]!,[]),(s.rip+3#64,argsAdd[1]!,[]),(s.rip+11#64,argsAdd[2]!,[])] := by
    rw [argument_images.2]
    change [(s.rip,argsAdd[0]!,[]),((step argsAdd[0]! s).rip,argsAdd[1]!,[]),
      ((step argsAdd[1]! (step argsAdd[0]! s)).rip,argsAdd[2]!,[])] = _
    have first : argsAdd[0]! = ⟨.lea .q .rdi (Crypto.ChaCha20.X86_64.fromReg .rbx 0#64),3⟩ := rfl
    have second : argsAdd[1]! = ⟨.lea .q .rsi (Crypto.ChaCha20.X86_64.fromReg .rsp 288#64),8⟩ := rfl
    rw [first,lea_reg _ _ _ _ _ ls,second,lea_reg _ _ _ _ _ (by exact ls)]
    simp only [BitVec.add_assoc]
    rfl
  unfold addHead
  simp only [trace s ls,trace t lt, fs.pc,ft.pc,fs.stack,ft.stack,pc,sp]

private theorem saved_other (i : Fin 6) :
    savedReg i ≠ .rsp ∧ savedReg i ≠ .rdi ∧ savedReg i ≠ .rsi ∧ savedReg i ≠ .rdx := by
  revert i
  decide +kernel

theorem double_entry_saved (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (doubleEntry base s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have ne := saved_other i
  simp only [doubleEntry,called,argument_images.1,argsDouble,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_reg _ _ _ _ _ live,lea_reg _ _ _ _ _ (by exact live)]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne.1)]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.2.1),Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.1)]

theorem add_entry_saved (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (addEntry base s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have ne := saved_other i
  simp only [addEntry,called,argument_images.2,argsAdd,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_reg _ .rdi .rbx 0#64 3 live]
  rw [lea_reg _ .rsi .rsp 288#64 8 (by exact live)]
  rw [lea_reg _ .rdx .rsp 0#64 4 (by exact live)]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne.1),Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.2.2),
    Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.2.1),Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.1)]

theorem final_head_public (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    finalHead s = finalHead t := by
  have fs := final_args_effect s ls
  have ft := final_args_effect t lt
  have trace (s : Cpu) (ls : s.ms = none) :
      parentTrace finalArgs s = [(s.rip,argsFinal[0]!,[]),(s.rip+4#64,argsFinal[1]!,[]),(s.rip+12#64,argsFinal[2]!,[])] := by
    rw [args_final]
    change [(s.rip,argsFinal[0]!,[]),((step argsFinal[0]! s).rip,argsFinal[1]!,[]),
      ((step argsFinal[1]! (step argsFinal[0]! s)).rip,argsFinal[2]!,[])] = _
    have first : argsFinal[0]! = ⟨.lea .q .rdi (Crypto.ChaCha20.X86_64.fromReg .rsp 0#64),4⟩ := rfl
    have second : argsFinal[1]! = ⟨.lea .q .rsi (Crypto.ChaCha20.X86_64.fromReg .rsp 288#64),8⟩ := rfl
    rw [first,lea_reg _ _ _ _ _ ls,second,lea_reg _ _ _ _ _ (by exact ls)]
    simp only [BitVec.add_assoc]
    rfl
  unfold finalHead
  simp only [trace s ls,trace t lt, fs.pc,ft.pc,fs.stack,ft.stack,pc,sp]

theorem final_entry_saved (base : Val) (s : Cpu) (live : s.ms = none) (i : Fin 6) :
    (finalEntry base s).regs.get (savedReg i) = s.regs.get (savedReg i) := by
  have ne := saved_other i
  simp only [finalEntry,called,args_final,argsFinal,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_reg _ .rdi .rsp 0#64 4 live]
  rw [lea_reg _ .rsi .rsp 288#64 8 (by exact live)]
  rw [lea_reg _ .rdx .rbx 0#64 3 (by exact live)]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm ne.1),Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.2.2),
    Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.2.1),Regs.get_set_ne _ _ _ _ (Ne.symm ne.2.1)]


#print axioms final_entry_saved
end Crypto.BlsG2Mul.Standard.X86_64
