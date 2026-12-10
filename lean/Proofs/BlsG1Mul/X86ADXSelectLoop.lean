import Proofs.BlsG1Mul.X86ADXSelectPublic

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

def selectPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => execute selectRound (selectPrefix s n)

def selectTrace (s : Cpu) : Nat → List Event
  | 0 => []
  | n + 1 => selectTrace s n ++ parentTrace selectRound (selectPrefix s n)

structure SelectorRights (auth : Authority) (s : Cpu) : Prop where
  readPoint : ∀ (i : Fin 18) p,
    DataByte ⟨false,s.regs.get .rsp + BitVec.ofNat 64 (i.val*8) + 144#64,8⟩ p →
      canonical p = true ∧ auth.readable p
  writePoint : ∀ (i : Fin 18) p,
    DataByte ⟨true,s.regs.get .rsp + BitVec.ofNat 64 (i.val*8) + 144#64,8⟩ p →
      canonical p = true ∧ auth.writable p
  readInput : ∀ (i : Fin 18) p,
    DataByte ⟨false,s.regs.get .rbp + BitVec.ofNat 64 (i.val*8),8⟩ p →
      canonical p = true ∧ auth.readable p

structure PrefixFacts (s out : Cpu) (n : Nat) : Prop where
  cursor : out.regs.get .r8 = BitVec.ofNat 64 (n*8)
  mask : out.regs.get .rax = s.regs.get .rax
  stack : out.regs.get .rsp = s.regs.get .rsp
  input : out.regs.get .rbp = s.regs.get .rbp
  pc : out.rip = s.rip + if n < 18 then 0#64 else 43#64
  live : out.ms = none

theorem selector_prefix {base : Val} {auth : Authority} (s : Cpu) (bit : Bool)
    (live : s.ms = none) (pc : s.rip = base + 415#64)
    (cursor : s.regs.get .r8 = 0#64) (mask : s.regs.get .rax = if bit then -1#64 else 0#64)
    (target : canonical s.rip = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (codeAuthority : CodeAuthority instructions base auth)
    (rights : SelectorRights auth s) (n : Nat) (bound : n ≤ 18) :
    LinkedReplay (family base) auth s (selectTrace s n) (selectPrefix s n) ∧
      PrefixFacts s (selectPrefix s n) n := by
  induction n with
  | zero => exact ⟨.nil _, ⟨cursor,rfl,rfl,rfl,by simp [selectPrefix],live⟩⟩
  | succ n ih =>
    let mid := selectPrefix s n
    let i : Fin 18 := ⟨n,by omega⟩
    obtain ⟨path,prev⟩ := ih (by omega)
    have here : mid.rip = s.rip := by rw [prev.pc,if_pos (by omega : n < 18),BitVec.add_zero]
    have hereCode := path.keeps_code ⟨codeAuthority.code,codeAuthority.separate⟩ code
    have lp : pointAddress mid = s.regs.get .rsp + BitVec.ofNat 64 (i.val*8) + 144#64 := by
      unfold pointAddress
      rw [show mid.regs.get .rsp = s.regs.get .rsp from prev.stack,
        show mid.regs.get .r8 = BitVec.ofNat 64 (n*8) from prev.cursor]
    have rp : inputAddress mid = s.regs.get .rbp + BitVec.ofNat 64 (i.val*8) := by
      unfold inputAddress
      rw [show mid.regs.get .rbp = s.regs.get .rbp from prev.input,
        show mid.regs.get .r8 = BitVec.ofNat 64 (n*8) from prev.cursor]
    obtain ⟨step,selected⟩ := select_step_replay i bit (here.trans pc) prev.live prev.cursor
      (prev.mask.trans mask) (here ▸ target) hereCode codeAuthority
      (by simpa only [lp] using rights.readPoint i)
      (by simpa only [rp] using rights.readInput i)
      (by simpa only [lp] using rights.writePoint i)
    change LinkedReplay (family base) auth s (selectTrace s n ++ _)
      (execute selectRound mid) ∧ PrefixFacts s (execute selectRound mid) (n+1)
    refine ⟨path.append step, ⟨?_,selected.mask.trans prev.mask,selected.stack.trans prev.stack,
      selected.input.trans prev.input,?_,selected.live⟩⟩
    · simpa [i] using selected.cursor
    · rw [selected.pc,here]

theorem selector_trace_public {base : Val} {authA authB : Authority} (a b : Cpu) (bitA bitB : Bool)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (pcA : a.rip = base + 415#64) (pcB : b.rip = base + 415#64)
    (cursorA : a.regs.get .r8 = 0#64) (cursorB : b.regs.get .r8 = 0#64)
    (maskA : a.regs.get .rax = if bitA then -1#64 else 0#64)
    (maskB : b.regs.get .rax = if bitB then -1#64 else 0#64)
    (targetA : canonical a.rip = true) (targetB : canonical b.rip = true)
    (codeA : Crypto.X86_64.FieldReplay.loaded instructions base a)
    (codeB : Crypto.X86_64.FieldReplay.loaded instructions base b)
    (authorityA : CodeAuthority instructions base authA) (authorityB : CodeAuthority instructions base authB)
    (rightsA : SelectorRights authA a) (rightsB : SelectorRights authB b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (input : a.regs.get .rbp = b.regs.get .rbp)
    (n : Nat) (bound : n ≤ 18) : selectTrace a n = selectTrace b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 18 := ⟨n,by omega⟩
    let x := selectPrefix a n
    let y := selectPrefix b n
    have fx := (selector_prefix a bitA liveA pcA cursorA maskA targetA codeA authorityA rightsA n (by omega)).2
    have fy := (selector_prefix b bitB liveB pcB cursorB maskB targetB codeB authorityB rightsB n (by omega)).2
    have xp : x.rip = a.rip := by rw [fx.pc,if_pos (by omega : n < 18),BitVec.add_zero]
    have yp : y.rip = b.rip := by rw [fy.pc,if_pos (by omega : n < 18),BitVec.add_zero]
    have trace := select_step_public i bitA bitB fx.live fy.live fx.cursor fy.cursor
      (fx.mask.trans maskA) (fy.mask.trans maskB) (xp ▸ targetA) (yp ▸ targetB)
      (xp.trans (pcA.trans (pcB.symm.trans yp.symm)))
      (fx.stack.trans (stack.trans fy.stack.symm)) (fx.input.trans (input.trans fy.input.symm))
    change selectTrace a n ++ parentTrace selectRound x = selectTrace b n ++ parentTrace selectRound y
    rw [ih (by omega),trace]

#print axioms selector_trace_public

#print axioms selector_prefix
end Crypto.BlsG1Mul.Standard.X86_64.ADX
