import Proofs.BlsMillerAdd.X86Moves
import Proofs.BlsG2Add.X86FillTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect load_word_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapper_observes wrapperEvents directCall)
open Crypto.BlsG2Add.X86_64 (access shared_access selectorGrants selector_grants_append
  selectorEvents selector_events_append CanWriteQ CanReadQ singleton_write observe_register_store
  observe_register_load copy_iterations_data copyWord copied copy_word copyWidth loadQ storeQ leaQ
  zeroStore zeroFold zero_fold zeroReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants)
open Crypto.BlsMiller.X86_64 (checkFragment checked_op)
variable [FeatureProfile]

theorem checked_fill : checkFragment true 326 (fillZ hasADX) = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem transfer_checked {ops : List Instr} {off : Nat} (ok : checkFragment true off ops = true)
    (s : Cpu) (a : Authority) : wrapperEvents ops s = selectorEvents ops s ∧
      (selectorGrants a ops s → DataGrants a ops s) := by
  induction ops generalizing off s with
  | nil => exact ⟨rfl,fun _ => trivial⟩
  | cons i tail ih =>
    simp only [checkFragment,Bool.and_eq_true] at ok
    have form := checked_op ok.1.1.1.2
    have ordinary := ok.1.1.2
    have noCall (d : Val) : i.op ≠ .call (.rel d) := by
      intro eq
      have yes : directCall i = true := by unfold directCall; rw [eq]
      rw [yes] at ordinary
      cases ordinary
    have same := (shared_access (.wrapper form noCall) s).trans (wrapper_observes s i noCall)
    have h := ih ok.2 (step i s)
    constructor
    · rw [wrapperEvents,selectorEvents,same,h.1]
    · intro grant
      rw [selectorGrants,same] at grant
      exact ⟨grant.1,h.2 grant.2⟩

private theorem zero_grants (a : Authority) (s : Cpu) (write : CanWriteQ a (s.regs.get .rcx)) :
    selectorGrants a zeroStore s := by
  have obs := observe_register_store s .rax .rcx 0 3
  rw [show (0 : Val) = 0#64 from rfl,BitVec.add_zero] at obs
  have head := singleton_write a s _ _ obs write
  exact ⟨head.1,⟨[],rfl,by simp⟩,trivial⟩

theorem fill_zero_data (a : Authority) (s : Cpu) (off : Val) (width n : Nat) (live : s.ms = none)
    (write : ∀ i < n, CanWriteQ a (s.regs.get .r14+off+BitVec.ofNat 64 (8 * i))) :
    selectorGrants a (zeroWords off width n) s := by
  let t := zeroPrepared s off width
  have init := zero_prepared s off width live
  have running : t.ms = none := by rw [show t = _ from init]; exact live
  have ptr : t.regs.get .rcx = s.regs.get .r14+off := by
    rw [show t = _ from init,Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rcx by decide),Regs.get_set_same]
  have run (k : Nat) : execute (List.replicate k zeroStore).flatten t = zeroFold k t := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show List.replicate (k+1) zeroStore = List.replicate k zeroStore ++ [zeroStore] from
        List.replicate_succ',List.flatten_append,execute_append,ih]
      rfl
  have body (k : Nat) (within : k ≤ n) :
      selectorGrants a (List.replicate k zeroStore).flatten t := by
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [show List.replicate (k+1) zeroStore = List.replicate k zeroStore ++ [zeroStore] from
        List.replicate_succ',List.flatten_append]
      refine (selector_grants_append _ _ _ _).mpr ⟨ih (by omega),?_⟩
      rw [run k]
      apply zero_grants
      rw [(zero_fold t running k).cursor,ptr]
      exact write k (by omega)
  unfold zeroWords
  exact (selector_grants_append _ _ _ _).mpr
    ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,body n (by omega)⟩

private theorem copy_word_observed (s : Cpu) (i : Nat) (live : s.ms = none) :
    let off := BitVec.ofNat 64 (8 * i)
    let len := if i = 0 then 3 else 4
    selectorEvents (copyWord i) s =
      [(s.rip,loadQ .rax (fromReg .rcx off) len,[⟨false,s.regs.get .rcx+off,8⟩]),
       (s.rip+BitVec.ofNat 64 len,storeQ (fromReg .rdx off) .rax len,[⟨true,s.regs.get .rdx+off,8⟩])] := by
  let off := BitVec.ofNat 64 (8 * i)
  let len := if i = 0 then 3 else 4
  let first := step (loadQ .rax (fromReg .rcx off) len) s
  have effect : first = _ := load_word_effect s .rax .rcx off len live
  change [(s.rip,_,(access s (loadQ .rax (fromReg .rcx off) len)).getD []),
    (first.rip,_,(access first (storeQ (fromReg .rdx off) .rax len)).getD [])] = _
  rw [observe_register_load,observe_register_store,effect,
    Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rdx by decide)]
  rfl

private theorem copy_walk_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sSrc : s.regs.get .rcx = t.regs.get .rcx) (sDst : s.regs.get .rdx = t.regs.get .rdx)
    (n : Nat) : selectorEvents ((List.range n).map copyWord).flatten s =
      selectorEvents ((List.range n).map copyWord).flatten t := by
  have same (k : Nat) : (copied k s).ms = none ∧ (copied k t).ms = none ∧
      (copied k s).rip = (copied k t).rip ∧ (copied k s).regs.get .rcx = (copied k t).regs.get .rcx ∧
      (copied k s).regs.get .rdx = (copied k t).regs.get .rdx := by
    induction k with
    | zero => exact ⟨ls,lt,pc,sSrc,sDst⟩
    | succ k ih =>
      have shape (u : Cpu) : copied (k+1) u = execute (copyWord k) (copied k u) := by
        simp [copied,List.range_succ,List.map_append,List.flatten_append,execute_append]
      rw [shape,shape]
      obtain ⟨_,holdA,liveA,pcA⟩ := copy_word (copied k s) k ih.1
      obtain ⟨_,holdB,liveB,pcB⟩ := copy_word (copied k t) k ih.2.1
      exact ⟨liveA,liveB,pcA.trans ((congrArg (·+BitVec.ofNat 64 (copyWidth k)) ih.2.2.1).trans pcB.symm),
        (holdA .rcx (by decide)).trans (ih.2.2.2.1.trans (holdB .rcx (by decide)).symm),
        (holdA .rdx (by decide)).trans (ih.2.2.2.2.trans (holdB .rdx (by decide)).symm)⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,selector_events_append,selector_events_append,ih]
    obtain ⟨l,r,atPC,src,dst⟩ := same n
    change _ ++ selectorEvents (copyWord n) (copied n s) = _ ++ selectorEvents (copyWord n) (copied n t)
    rw [copy_word_observed _ _ l,copy_word_observed _ _ r,atPC,src,dst]

theorem real_public {s t : Cpu} (adx : Bool)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (base : s.regs.get .r14 = t.regs.get .r14) :
    selectorEvents (realCode adx) s = selectorEvents (realCode adx) t := by
  have start (u : Cpu) (live : u.ms = none) :
      selectorEvents (oneAddressing adx 326 192#64) u =
        [(u.rip,(oneAddressing adx 326 192#64)[0]!,[]),(u.rip+7#64,(oneAddressing adx 326 192#64)[1]!,[])] := by
    change [(u.rip,_,[]),((step (leaQ .rcx (relative _) 7) u).rip,_,[])] = _
    simp [leaQ,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setReg,Cpu.setRip,oneAddressing,relative]
  have left := copy_prefix adx 326 192#64 s ls
  have right := copy_prefix adx 326 192#64 t lt
  have sl : (preparedOne adx 326 192#64 s).ms = none := by rw [left]; exact ls
  have tl : (preparedOne adx 326 192#64 t).ms = none := by rw [right]; exact lt
  have now : (preparedOne adx 326 192#64 s).rip = (preparedOne adx 326 192#64 t).rip := by rw [left,right,pc]
  have src : (preparedOne adx 326 192#64 s).regs.get .rcx = (preparedOne adx 326 192#64 t).regs.get .rcx := by
    rw [left,right,pc]
    simp [Regs.get_set_ne,Regs.get_set_same]
  have dst : (preparedOne adx 326 192#64 s).regs.get .rdx = (preparedOne adx 326 192#64 t).regs.get .rdx := by
    rw [left,right,base,Regs.get_set_same,Regs.get_set_same]
  change selectorEvents (oneAddressing adx 326 192#64 ++ (List.range 6 |>.map copyWord).flatten) s =
    selectorEvents (oneAddressing adx 326 192#64 ++ (List.range 6 |>.map copyWord).flatten) t
  rw [selector_events_append,selector_events_append,start _ ls,start _ lt,pc]
  exact congrArg (fun trace => _ ++ trace) (copy_walk_public sl tl now src dst 6)

private theorem zero_store_observed (s : Cpu) (live : s.ms = none) :
    selectorEvents zeroStore s =
    [(s.rip,zeroStore[0]!,[⟨true,s.regs.get .rcx,8⟩]),(s.rip+3#64,zeroStore[1]!,[])] := by
  let t := step (storeQ (fromReg .rcx) .rax 3) s
  have stored : t = _ := save_word_effect s .rcx 0 .rax 3 live
  change [(s.rip,_,(access s (storeQ (fromReg .rcx) .rax 3)).getD []),(t.rip,_,[])] = _
  rw [observe_register_store,stored,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
  rfl

private theorem zero_walk_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (ptr : s.regs.get .rcx = t.regs.get .rcx) (n : Nat) :
    selectorEvents (List.replicate n zeroStore).flatten s =
    selectorEvents (List.replicate n zeroStore).flatten t := by
  have exec (u : Cpu) (k : Nat) : execute (List.replicate k zeroStore).flatten u = zeroFold k u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show List.replicate (k+1) zeroStore = List.replicate k zeroStore ++ [zeroStore] from List.replicate_succ',
        List.flatten_append,execute_append,ih]
      rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show List.replicate (n+1) zeroStore = List.replicate n zeroStore ++ [zeroStore] from List.replicate_succ',
      List.flatten_append,selector_events_append,selector_events_append,ih,exec,exec]
    have left := zero_fold s ls n
    have right := zero_fold t lt n
    rw [show ([zeroStore] : List (List Instr)).flatten = zeroStore from rfl,
      zero_store_observed _ left.live,zero_store_observed _ right.live,
      left.pc,right.pc,pc,left.cursor,right.cursor,ptr]

theorem zero_public {s t : Cpu} (off : Val) (width n : Nat)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (base : s.regs.get .r14 = t.regs.get .r14) :
    selectorEvents (zeroWords off width n) s = selectorEvents (zeroWords off width n) t := by
  let pre := [leaQ .rcx (fromReg .r14 off) width,zeroReg .rax]
  have start (q : Cpu) (live : q.ms = none) :
      selectorEvents pre q = [(q.rip,pre[0]!,[]),(q.rip+BitVec.ofNat 64 width,pre[1]!,[])] := by
    change [(q.rip,_,[]),((step (leaQ .rcx (fromReg .r14 off) width) q).rip,_,[])] = _
    rw [show step (leaQ .rcx (fromReg .r14 off) width) q = _ from lea_reg _ _ _ _ _ live]
    rfl
  have left := zero_prepared s off width ls
  have right := zero_prepared t off width lt
  have sl : (zeroPrepared s off width).ms = none := by rw [left]; exact ls
  have tl : (zeroPrepared t off width).ms = none := by rw [right]; exact lt
  have now : (zeroPrepared s off width).rip = (zeroPrepared t off width).rip := by rw [left,right,pc]
  have ptr : (zeroPrepared s off width).regs.get .rcx = (zeroPrepared t off width).regs.get .rcx := by
    rw [left,right,base]
    simp [Regs.get_set_ne,Regs.get_set_same]
  unfold zeroWords
  rw [selector_events_append,selector_events_append,start _ ls,start _ lt,pc]
  exact congrArg (fun trace => _ ++ trace) (zero_walk_public sl tl now ptr n)

#print axioms checked_fill
#print axioms transfer_checked
#print axioms fill_zero_data
#print axioms real_public
#print axioms zero_public

end Crypto.BlsMillerAdd.X86_64
