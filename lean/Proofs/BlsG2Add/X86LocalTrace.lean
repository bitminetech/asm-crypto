import Proofs.BlsG2Add.X86Selected
import Proofs.BlsG2Add.X86IdentityPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7600000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.X86_64 (Event DataByte)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append load_word_effect save_word_effect)
open Crypto.BlsG2Double.X86_64 (testWord fold_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

local macro "observed" : tactic =>
  `(tactic| simp (config := {decide := true}) [selectorEvents,testWord,access,BlsG2Double.X86_64.wrapperAccesses,
    BlsG1Double.X86_64.wrapperAccesses,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    show (0 : Val) = 0#64 from rfl,BitVec.add_assoc])

private theorem masks_observed (s : Cpu) (d : GPR) :
    selectorEvents (maskOps d) s = wrapperEvents (maskOps d) s := by
  rfl

theorem mask_code_public {s t : Cpu} (d : GPR) (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    selectorEvents (maskCode d) s = selectorEvents (maskCode d) t := by
  let i := BlsG2Double.X86_64.compare
  have left := step_test_reg_reg (s := s) (len := 3) .q .rax .rax ls
  have right := step_test_reg_reg (s := t) (len := 3) .q .rax .rax lt
  have after : (step i s).rip = (step i t).rip := by
    change (step BlsG2Double.X86_64.compare s).rip = (step BlsG2Double.X86_64.compare t).rip
    rw [BlsG2Double.X86_64.compare,left,right,pc]
  have l : (step i s).ms = none := by change (step BlsG2Double.X86_64.compare s).ms = _; rw [BlsG2Double.X86_64.compare,left]; exact ls
  have r : (step i t).ms = none := by change (step BlsG2Double.X86_64.compare t).ms = _; rw [BlsG2Double.X86_64.compare,right]; exact lt
  change (s.rip,i,[]) :: selectorEvents (maskOps d) (step i s) = (t.rip,i,[]) :: selectorEvents (maskOps d) (step i t)
  rw [pc,masks_observed,masks_observed,mask_public d after l r]

private theorem comparePair_observed (s : Cpu) (live : s.ms = none) :
    selectorEvents comparePair s =
      [(s.rip,comparePair[0]!,[⟨false,s.regs.get .rcx,8⟩]),
       (s.rip+3#64,comparePair[1]!,[⟨false,s.regs.get .rdx,8⟩]),
       (s.rip+6#64,comparePair[2]!,[]),(s.rip+9#64,comparePair[3]!,[]),
       (s.rip+13#64,comparePair[4]!,[])] := by
  let a := step (loadQ .r8 (fromReg .rcx) 3) s
  let b := step ⟨.bin .xor .q (.reg .r8) (.mem (fromReg .rdx)),3⟩ a
  let c := step ⟨.bin .or .q (.reg .rax) (.reg .r8),3⟩ b
  let d := step (leaQ .rcx (fromReg .rcx 8) 4) c
  have f0 : a = _ := load_word_effect s .r8 .rcx 0 3 live
  have f1 : b = _ := step_xor_reg_op (s := a) (len := 3) .q .r8 false (.mem (fromReg .rdx))
    (by rw [f0]; exact live) rfl
  have f2 : c = _ := step_or_reg_op (s := b) (len := 3) .q .rax false (.reg .r8)
    (by rw [f1,f0]; exact live) rfl
  have f3 : d = _ := lea_reg c .rcx .rcx 8 4 (by rw [f2,f1,f0]; exact live)
  change [(s.rip,comparePair[0]!, (access s comparePair[0]!).getD []),
    (a.rip,comparePair[1]!, (access a comparePair[1]!).getD []),
    (b.rip,comparePair[2]!,[]),(c.rip,comparePair[3]!,[]),(d.rip,comparePair[4]!,[])] = _
  rw [show (access s comparePair[0]!).getD [] = _ from congrArg (fun v => v.getD [])
    (observe_register_load s .r8 .rcx 0 3)]
  have rd : (access a comparePair[1]!).getD [] = [⟨false,a.regs.get .rdx,8⟩] := by
    change [(⟨false,(fromReg .rdx).addr a (a.rip+3#64),8⟩ : DataAccess)] = _
    simp [fromReg,Ea.addr,Ea.offset,show (0 : Val) = 0#64 from rfl]
  rw [rd,f3,f2,f1,f0]
  simp [Regs.get_set_ne,show (0 : Val) = 0#64 from rfl,BitVec.add_assoc]

private theorem compare_start_observed (s : Cpu) (l r : Val) (live : s.ms = none) :
    selectorEvents [leaQ .rcx (fromReg .rsp l) 8,leaQ .rdx (fromReg .rsp r) 8,zeroReg .rax] s =
      [(s.rip,leaQ .rcx (fromReg .rsp l) 8,[]),(s.rip+8#64,leaQ .rdx (fromReg .rsp r) 8,[]),
        (s.rip+16#64,zeroReg .rax,[])] := by
  let a := step (leaQ .rcx (fromReg .rsp l) 8) s
  let b := step (leaQ .rdx (fromReg .rsp r) 8) a
  have h₁ : a = _ := lea_reg s .rcx .rsp l 8 live
  have h₂ : b = _ := lea_reg a .rdx .rsp r 8 (by rw [h₁]; exact live)
  change [(s.rip,_,[]),(a.rip,_,[]),(b.rip,_,[])] = _
  rw [h₂,h₁]
  simp only [BitVec.add_assoc]
  rfl

private theorem compare_fold_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (lhs : s.regs.get .rcx = t.regs.get .rcx) (rhs : s.regs.get .rdx = t.regs.get .rdx)
    (n : Nat) : selectorEvents (List.replicate n comparePair).flatten s = selectorEvents (List.replicate n comparePair).flatten t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) comparePair = List.replicate n comparePair ++ [comparePair] from List.replicate_succ',
      List.flatten_append,selector_events_append,selector_events_append,ih,compare_repeats,compare_repeats]
    have sFacts := compare_fold s ls n
    have tFacts := compare_fold t lt n
    rw [show ([comparePair] : List (List Instr)).flatten = comparePair from rfl,
      comparePair_observed _ sFacts.live,comparePair_observed _ tFacts.live,sFacts.rip,tFacts.rip,pc,
      sFacts.left,tFacts.left,lhs,sFacts.right,tFacts.right,rhs]

theorem compare_public {s t : Cpu} (l r : Val) (d : GPR) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    selectorEvents (compareCode l r d) s = selectorEvents (compareCode l r d) t := by
  obtain ⟨sl,sr,_,_,scp,runningS⟩ := comparison_init s l r ls
  obtain ⟨tl,tr,_,_,tcp,runningT⟩ := comparison_init t l r lt
  let a := comparisonInit s l r
  let b := comparisonInit t l r
  have headPC : a.rip = b.rip := scp.trans ((congrArg (·+18#64) pc).trans tcp.symm)
  have middle := compare_fold_public runningS runningT headPC
    (sl.trans ((congrArg (·+l) sp).trans tl.symm)) (sr.trans ((congrArg (·+r) sp).trans tr.symm)) 12
  have u := compare_fold a runningS 12
  have v := compare_fold b runningT 12
  have close := mask_code_public d (u.rip.trans ((congrArg (·+BitVec.ofNat 64 (17*12)) headPC).trans v.rip.symm))
    u.live v.live
  let h := [leaQ .rcx (fromReg .rsp l) 8,leaQ .rdx (fromReg .rsp r) 8,zeroReg .rax]
  let body := (List.replicate 12 comparePair).flatten
  have split : compareCode l r d = (h ++ body) ++ maskCode d := rfl
  rw [split]
  simp only [selector_events_append,execute_append]
  change (selectorEvents h s ++ selectorEvents body a) ++ selectorEvents (maskCode d) (execute body a) =
    (selectorEvents h t ++ selectorEvents body b) ++ selectorEvents (maskCode d) (execute body b)
  rw [show execute body a = compared 12 a from compare_repeats _ _,
    show execute body b = compared 12 b from compare_repeats _ _,close,
    show selectorEvents body a = selectorEvents body b from middle]
  change (selectorEvents h s ++ _) ++ _ = (selectorEvents h t ++ _) ++ _
  have starters : selectorEvents h s = selectorEvents h t := by
    unfold h
    rw [compare_start_observed _ _ _ ls,compare_start_observed _ _ _ lt,pc]
  rw [starters]

private theorem scanWord_observed (s : Cpu) (live : s.ms = none) :
    selectorEvents testWord s =
      [(s.rip,testWord[0]!,[⟨false,s.regs.get .rcx,8⟩]),(s.rip+3#64,testWord[1]!,[])] := by
  observed
  change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩ s).rip = _
  rw [step_or_reg_op (s := s) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) live rfl]

theorem scan_public {s t : Cpu} (r d : GPR) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (base : s.regs.get r = t.regs.get r) :
    selectorEvents (scanCode r d) s = selectorEvents (scanCode r d) t := by
  let a := scanStart s r
  let b := scanStart t r
  have sa := scan_start s r ls
  have sb := scan_start t r lt
  have here : a.rip = b.rip := by unfold a b; rw [sa,sb,pc]
  have ptr : a.regs.get .rcx = b.regs.get .rcx := by
    unfold a b
    rw [sa,sb]
    simp [Regs.get_set_ne,Regs.get_set_same,base]
  have la : a.ms = none := by unfold a; rw [sa]; exact ls
  have lb : b.ms = none := by unfold b; rw [sb]; exact lt
  have scanLoop (n : Nat) : selectorEvents (List.replicate n testWord).flatten a =
      selectorEvents (List.replicate n testWord).flatten b := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show List.replicate (n+1) testWord = List.replicate n testWord ++ [testWord] from List.replicate_succ',
        List.flatten_append,selector_events_append,selector_events_append,ih,scan_repeats,scan_repeats]
      have x := scanned_fold a la n
      have y := scanned_fold b lb n
      rw [show ([testWord] : List (List Instr)).flatten = testWord from rfl,
        scanWord_observed _ x.live,scanWord_observed _ y.live,x.rip,y.rip,here,x.cursor,y.cursor,ptr]
  have x := scanned_fold a la 12
  have y := scanned_fold b lb 12
  have close := mask_code_public d (x.rip.trans ((congrArg (·+BitVec.ofNat 64 (7*12)) here).trans y.rip.symm))
    x.live y.live
  have start (q : Cpu) (live : q.ms = none) :
      selectorEvents (scanInit r) q = [(q.rip,(scanInit r)[0]!,[]),(q.rip+7#64,(scanInit r)[1]!,[])] := by
    change [(q.rip,_,[]),((step (leaQ .rcx (fromReg r 192) 7) q).rip,_,[])] = _
    rw [show step (leaQ .rcx (fromReg r 192) 7) q = _ from lea_reg _ _ _ _ _ live]
    rfl
  let body := (List.replicate 12 testWord).flatten
  have split : scanCode r d = (scanInit r ++ body) ++ maskCode d := rfl
  rw [split]
  simp only [selector_events_append,execute_append]
  change (selectorEvents (scanInit r) s ++ selectorEvents body a) ++ selectorEvents (maskCode d) (execute body a) =
    (selectorEvents (scanInit r) t ++ selectorEvents body b) ++ selectorEvents (maskCode d) (execute body b)
  rw [show execute body a = scanFold 12 a from scan_repeats _ _,
    show execute body b = scanFold 12 b from scan_repeats _ _,close,
    show selectorEvents body a = selectorEvents body b from scanLoop 12,start _ ls,start _ lt,pc]

end Crypto.BlsG2Add.X86_64
