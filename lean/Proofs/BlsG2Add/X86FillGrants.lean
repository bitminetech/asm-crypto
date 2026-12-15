import Proofs.BlsG2Add.X86SelectionPath
import Proofs.BlsG2Add.X86Fill

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6600000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append load_word_effect)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG2Double (pointRegion)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

theorem observe_register_store (s : Cpu) (r b : GPR) (off : Val) (len : Nat) :
    access s (storeQ (fromReg b off) r len) = some [⟨true,s.regs.get b+off,8⟩] := by
  change some ([⟨true,(fromReg b off).addr s (s.rip+BitVec.ofNat 64 len),8⟩] : List DataAccess) = _
  simp [fromReg,Ea.addr,Ea.offset,BitVec.add_assoc]

theorem observe_register_load (s : Cpu) (r b : GPR) (off : Val) (len : Nat) :
    access s (loadQ r (fromReg b off) len) = some [⟨false,s.regs.get b+off,8⟩] := by
  change some ([⟨false,(fromReg b off).addr s (s.rip+BitVec.ofNat 64 len),8⟩] : List DataAccess) = _
  simp [fromReg,Ea.addr,Ea.offset,BitVec.add_assoc]

theorem copy_data (a : Authority) (s : Cpu) (i : Nat) (live : s.ms = none)
    (read : CanReadQ a (s.regs.get .rcx+BitVec.ofNat 64 (8 * i)))
    (write : CanWriteQ a (s.regs.get .rdx+BitVec.ofNat 64 (8 * i))) :
    selectorGrants a (copyWord i) s := by
  let disp := BitVec.ofNat 64 (8 * i)
  let width := if i = 0 then 3 else 4
  let t := step (loadQ .rax (fromReg .rcx disp) width) s
  have addr : t.regs.get .rdx = s.regs.get .rdx := by
    rw [show t = _ from load_word_effect s .rax .rcx disp width live]
    exact Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .rdx by decide)
  have first := singleton_read a s _ _ (observe_register_load s .rax .rcx disp width) read
  have store := singleton_write a t _ _ (observe_register_store t .rax .rdx disp width) (by
    rw [addr]
    exact write)
  exact ⟨first.1,store⟩

theorem copy_iterations_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ∀ i : Fin 6, CanReadQ a (s.regs.get .rcx+BitVec.ofNat 64 (8 * i.val)))
    (write : ∀ i : Fin 6, CanWriteQ a (s.regs.get .rdx+BitVec.ofNat 64 (8 * i.val)))
    (n : Nat) (fit : n ≤ 6) :
    selectorGrants a ((List.range n).map copyWord).flatten s := by
  have kept (n : Nat) : (copied n s).ms = none ∧
      (copied n s).regs.get .rcx = s.regs.get .rcx ∧ (copied n s).regs.get .rdx = s.regs.get .rdx := by
    induction n with
    | zero => exact ⟨live,rfl,rfl⟩
    | succ n ih =>
      rw [show copied (n+1) s = execute (copyWord n) (copied n s) by
        simp [copied,List.range_succ,List.map_append,List.flatten_append,execute_append]]
      have done := copy_word (copied n s) n ih.1
      exact ⟨done.2.2.1,(done.2.1 _ (by decide)).trans ih.2.1,(done.2.1 _ (by decide)).trans ih.2.2⟩
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatten_append]
    refine (selector_grants_append _ _ _ _).mpr ⟨ih (by omega),?_⟩
    change selectorGrants a (copyWord n) (copied n s)
    have old := kept n
    exact copy_data a _ n old.1 (by rw [old.2.1]; exact read ⟨n,by omega⟩)
      (by rw [old.2.2]; exact write ⟨n,by omega⟩)

theorem fill_copy_data {base : Val} (a : Authority) (s : Cpu) (live : s.ms = none) (pc : Nat) (off : Val)
    (location : s.rip = base+BitVec.ofNat 64 pc)
    (read : ∀ i : Fin 6, CanReadQ a ((oneRegion base).base+BitVec.ofNat 64 (8 * i.val)))
    (write : ∀ i : Fin 6, CanWriteQ a (s.regs.get .r13+off+BitVec.ofNat 64 (8 * i.val))) :
    selectorGrants a (fillOne pc off) s := by
  let init := preparedOne pc off s
  have enter := copy_prefix pc off s live
  have run : init.ms = none := by rw [show init = _ from enter]; exact live
  have output : init.regs.get .rdx = s.regs.get .r13+off := by rw [show init = _ from enter,Regs.get_set_same]
  have input : init.regs.get .rcx = (oneRegion base).base := by
    rw [show init = _ from enter,Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .rcx by decide),Regs.get_set_same,location]
    change base+BitVec.ofNat 64 pc+7#64+BitVec.ofInt 64 (x86MontgomeryOneDelta - pc - 7) =
      base+BitVec.ofInt 64 x86MontgomeryOneDelta
    simp only [BitVec.add_assoc]
    rw [show BitVec.ofNat 64 pc = BitVec.ofInt 64 (Int.ofNat pc) from rfl,
      ← show BitVec.ofInt 64 7 = 7#64 from rfl,← BitVec.ofInt_add,← BitVec.ofInt_add]
    have total : Int.ofNat pc + (7 + (x86MontgomeryOneDelta - (pc : Int) - 7)) = x86MontgomeryOneDelta := by
      change (pc : Int) + (7 + (x86MontgomeryOneDelta - (pc : Int) - 7)) = x86MontgomeryOneDelta
      omega
    rw [total]
  change selectorGrants a (oneAddressing pc off ++ (List.range 6 |>.map copyWord).flatten) s
  refine (selector_grants_append _ _ _ _).mpr ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
  exact copy_iterations_data a init run (fun i => by rw [input]; exact read i)
    (fun i => by rw [output]; exact write i) 6 (by decide)

private theorem zero_grants (a : Authority) (s : Cpu) (write : CanWriteQ a (s.regs.get .rcx)) :
    selectorGrants a zeroStore s := by
  have obs := observe_register_store s .rax .rcx 0 3
  rw [show (0 : Val) = 0#64 from rfl,BitVec.add_zero] at obs
  have head := singleton_write a s _ _ obs write
  exact ⟨head.1,⟨[],rfl,by simp⟩,trivial⟩

theorem fill_zero_data (a : Authority) (s : Cpu) (off : Val) (width n : Nat) (live : s.ms = none)
    (write : ∀ i < n, CanWriteQ a (s.regs.get .r13+off+BitVec.ofNat 64 (8 * i))) :
    selectorGrants a (zeroWords off width n) s := by
  let t := zeroPrepared s off width
  have init := zero_prepared s off width live
  have running : t.ms = none := by rw [show t = _ from init]; exact live
  have ptr : t.regs.get .rcx = s.regs.get .r13+off := by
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

theorem fill_data {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 1474) (facts : FillFacts c s) :
    selectorGrants c.authority fillCode s := by
  let a := afterHead s
  let b := afterFirst s
  let d := afterZeros s
  let e := afterSecond s
  let f := afterFinal s
  let dest := infinityAddress c.cpu
  have read (i : Fin 6) : CanReadQ c.authority ((oneRegion base).base+BitVec.ofNat 64 (8 * i.val)) := by
    intro p hit
    obtain ⟨j,bound,rfl⟩ := hit
    change j < 8 at bound
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.readOne _ (caller_region_contains_offset _ c.oneValid _ (by change _ < 48; have := i.isLt; omega))
  have write (off : Nat) (fit : off+8 ≤ 288) : CanWriteQ c.authority (dest+BitVec.ofNat 64 off) := by
    intro p hit
    obtain ⟨j,bound,rfl⟩ := hit
    change j < 8 at bound
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.writeStack _ (infinity_inside c _ (caller_region_contains_offset _ (infinity_valid c) _ (by change _ < 288; omega)))
  have g1 : selectorGrants c.authority (fillOne 1485 0) a :=
    fill_copy_data c.authority a facts.phases.headLive 1485 0 facts.phases.headPC read (fun i => by
      rw [facts.phases.infHead,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      exact write _ (by have := i.isLt; omega))
  have g2 : selectorGrants c.authority (zeroWords 48 4 6) b :=
    fill_zero_data c.authority b 48 4 6 facts.phases.first.live (fun i hi => by
      rw [facts.phases.infFirst,BitVec.add_assoc,← show BitVec.ofNat 64 48 = (48 : Val) from rfl,← BitVec.ofNat_add]
      exact write _ (by omega))
  have pc : d.rip = base+1590#64 := by
    rw [show d.rip = _ from facts.phases.zero.pc,show b.rip = _ from facts.phases.first.pc,
      show a.rip = _ from facts.phases.headPC,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have g3 : selectorGrants c.authority (fillOne 1590 96) d :=
    fill_copy_data c.authority d facts.phases.zero.live 1590 96 pc read (fun i => by
      rw [facts.phases.infZeros,BitVec.add_assoc,← show BitVec.ofNat 64 96 = (96 : Val) from rfl,← BitVec.ofNat_add]
      exact write _ (by have := i.isLt; omega))
  have g4 : selectorGrants c.authority (zeroWords 144 7 18) e :=
    fill_zero_data c.authority e 144 7 18 facts.phases.second.live (fun i hi => by
      rw [facts.phases.infSecond,BitVec.add_assoc,← show BitVec.ofNat 64 144 = (144 : Val) from rfl,← BitVec.ofNat_add]
      exact write _ (by omega))
  rw [fill_split]
  refine (selector_grants_append _ _ _ _).mpr ⟨?_,?_⟩
  · refine (selector_grants_append _ _ _ _).mpr ⟨?_,?_⟩
    · refine (selector_grants_append _ _ _ _).mpr ⟨?_,?_⟩
      · refine (selector_grants_append _ _ _ _).mpr ⟨?_,?_⟩
        · exact (selector_grants_append _ _ _ _).mpr ⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,g1⟩
        · simpa only [execute_append] using g2
      · simpa only [execute_append] using g3
    · simpa only [execute_append] using g4
  · simpa only [execute_append] using (show selectorGrants c.authority fillClear f from ⟨⟨[],rfl,by simp⟩,trivial⟩)

theorem fill_replay {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 1474) (facts : FillFacts c s) :
    LinkedReplay (family base) c.authority s (selectorEvents fillCode s) (preparedSelection s) := by
  rw [← exact_fill]
  exact selector_replay exact_replay_selectors.2.2.2.2.1 ready.ready.pc
    (by simpa only [Image.addr,c.pc] using ready.ready.placed.images .wrapper)
    (by simpa only [Image.addr,c.pc] using c.codeRights .wrapper)
    (fill_data c ready facts) (by rw [exact_fill]; exact facts.live)

end Crypto.BlsG2Add.X86_64
