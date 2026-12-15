import Proofs.BlsG2Add.X86Selected

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6800000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect load_word_effect)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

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

private theorem fill_one_public {s t : Cpu} (which : Nat) (off : Val)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (base : s.regs.get .r13 = t.regs.get .r13) :
    selectorEvents (fillOne which off) s = selectorEvents (fillOne which off) t := by
  have start (u : Cpu) (live : u.ms = none) :
      selectorEvents (oneAddressing which off) u =
        [(u.rip,(oneAddressing which off)[0]!,[]),(u.rip+7#64,(oneAddressing which off)[1]!,[])] := by
    change [(u.rip,_,[]),((step (leaQ .rcx (relative _) 7) u).rip,_,[])] = _
    simp [leaQ,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setReg,Cpu.setRip,oneAddressing,relative]
  have left := copy_prefix which off s ls
  have right := copy_prefix which off t lt
  have sl : (preparedOne which off s).ms = none := by rw [left]; exact ls
  have tl : (preparedOne which off t).ms = none := by rw [right]; exact lt
  have now : (preparedOne which off s).rip = (preparedOne which off t).rip := by rw [left,right,pc]
  have src : (preparedOne which off s).regs.get .rcx = (preparedOne which off t).regs.get .rcx := by
    rw [left,right,pc]
    simp [Regs.get_set_ne,Regs.get_set_same]
  have dst : (preparedOne which off s).regs.get .rdx = (preparedOne which off t).regs.get .rdx := by
    rw [left,right,base,Regs.get_set_same,Regs.get_set_same]
  change selectorEvents (oneAddressing which off ++ (List.range 6 |>.map copyWord).flatten) s =
    selectorEvents (oneAddressing which off ++ (List.range 6 |>.map copyWord).flatten) t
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

private theorem fill_zero_public {s t : Cpu} (off : Val) (width n : Nat)
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) (base : s.regs.get .r13 = t.regs.get .r13) :
    selectorEvents (zeroWords off width n) s = selectorEvents (zeroWords off width n) t := by
  let pre := [leaQ .rcx (fromReg .r13 off) width,zeroReg .rax]
  have start (q : Cpu) (live : q.ms = none) :
      selectorEvents pre q = [(q.rip,pre[0]!,[]),(q.rip+BitVec.ofNat 64 width,pre[1]!,[])] := by
    change [(q.rip,_,[]),((step (leaQ .rcx (fromReg .r13 off) width) q).rip,_,[])] = _
    rw [show step (leaQ .rcx (fromReg .r13 off) width) q = _ from lea_reg _ _ _ _ _ live]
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

theorem fill_public {base : Val} {a b : Invocation base} {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (same : infinityAddress a.cpu = infinityAddress b.cpu)
    (left : FillFacts a s) (right : FillFacts b t) :
    selectorEvents fillCode s = selectorEvents fillCode t := by
  have head (u : Cpu) (live : u.ms = none) :
      selectorEvents fillHead u = [(u.rip,fillHead[0]!,[]),(u.rip+3#64,fillHead[1]!,[])] := by
    change [(u.rip,_,[]),((step inversion u).rip,_,[])] = _
    simp [inversion,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.setReg,Cpu.setRip,Cpu.writeOperand,Cpu.readOperand,Cpu.getReg,fillHead]
  have aPC := left.phases.headPC.trans right.phases.headPC.symm
  have bPC : (afterFirst s).rip = (afterFirst t).rip :=
    left.phases.first.pc.trans ((congrArg (·+57#64) aPC).trans right.phases.first.pc.symm)
  have dPC : (afterZeros s).rip = (afterZeros t).rip :=
    left.phases.zero.pc.trans ((congrArg (·+48#64) bPC).trans right.phases.zero.pc.symm)
  have ePC : (afterSecond s).rip = (afterSecond t).rip :=
    left.phases.second.pc.trans ((congrArg (·+57#64) dPC).trans right.phases.second.pc.symm)
  have fPC : (afterFinal s).rip = (afterFinal t).rip :=
    left.phases.finish.pc.trans ((congrArg (·+135#64) ePC).trans right.phases.finish.pc.symm)
  have aPtr := left.phases.infHead.trans (same.trans right.phases.infHead.symm)
  have bPtr := left.phases.infFirst.trans (same.trans right.phases.infFirst.symm)
  have dPtr := left.phases.infZeros.trans (same.trans right.phases.infZeros.symm)
  have ePtr := left.phases.infSecond.trans (same.trans right.phases.infSecond.symm)
  have first := fill_one_public 1485 0 left.phases.headLive right.phases.headLive aPC aPtr
  have zero := fill_zero_public 48 4 6 left.phases.first.live right.phases.first.live bPC bPtr
  have second := fill_one_public 1590 96 left.phases.zero.live right.phases.zero.live dPC dPtr
  have finish := fill_zero_public 144 7 18 left.phases.second.live right.phases.second.live ePC ePtr
  have clear : selectorEvents fillClear (afterFinal s) = selectorEvents fillClear (afterFinal t) := by
    change [((afterFinal s).rip,zeroReg .rcx,[])] = [((afterFinal t).rip,zeroReg .rcx,[])]
    rw [fPC]
  rw [fill_split]
  simp only [selector_events_append,execute_append]
  change ((((selectorEvents fillHead s ++ selectorEvents (fillOne 1485 0) (afterHead s)) ++
    selectorEvents (zeroWords 48 4 6) (afterFirst s)) ++ selectorEvents (fillOne 1590 96) (afterZeros s)) ++
    selectorEvents (zeroWords 144 7 18) (afterSecond s)) ++ selectorEvents fillClear (afterFinal s) =
    ((((selectorEvents fillHead t ++ selectorEvents (fillOne 1485 0) (afterHead t)) ++
    selectorEvents (zeroWords 48 4 6) (afterFirst t)) ++ selectorEvents (fillOne 1590 96) (afterZeros t)) ++
    selectorEvents (zeroWords 144 7 18) (afterSecond t)) ++ selectorEvents fillClear (afterFinal t)
  rw [head _ ls,head _ lt,pc,first,zero,second,finish,clear]

end Crypto.BlsG2Add.X86_64
