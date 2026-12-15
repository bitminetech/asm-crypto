import Proofs.BlsG2Add.X86SelectLoop
import Proofs.BlsG2Add.X86ComparePath

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6800000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def selectorReadBases : List (GPR × Val) := [(.r13,0),(.rsp,0),(.rsp,768),(.rbx,0),(.rbp,0)]

theorem observed_load (s : Cpu) (r b : GPR) (off : Val) (len : Nat) :
    access s (loadQ r (indexed b off) len) = some [⟨false, atWord s b off,8⟩] := by
  change some ([⟨false,(indexed b off).addr s (s.rip+BitVec.ofNat 64 len),8⟩] : List DataAccess) = _
  rw [indexed_addr]

theorem observed_store (s : Cpu) (b r : GPR) (len : Nat) :
    access s (storeQ (indexed b) r len) = some [⟨true,atWord s b 0,8⟩] := by
  change some ([⟨true,(indexed b 0).addr s (s.rip+BitVec.ofNat 64 len),8⟩] : List DataAccess) = _
  rw [indexed_addr]

theorem singleton_read (a : Authority) (s : Cpu) (i : Instr) (p : Val)
    (seen : access s i = some [⟨false,p,8⟩]) (right : CanReadQ a p) :
    selectorGrants a [i] s := by
  refine ⟨⟨_,seen,?_⟩,trivial⟩
  intro d hit q cell
  obtain rfl := List.mem_singleton.mp hit
  exact right q cell

theorem singleton_write (a : Authority) (s : Cpu) (i : Instr) (p : Val)
    (seen : access s i = some [⟨true,p,8⟩]) (right : CanWriteQ a p) :
    selectorGrants a [i] s := by
  refine ⟨⟨_,seen,?_⟩,trivial⟩
  intro d hit q cell
  obtain rfl := List.mem_singleton.mp hit
  exact right q cell

private theorem with_grants (a : Authority) (s : Cpu) (b m : GPR) (off : Val) (len : Nat)
    (read : CanReadQ a (atWord s b off)) : selectorGrants a (selectWith (indexed b off) len m) s := by
  have head := singleton_read a s _ _ (observed_load s .rdx b off len) read
  exact ⟨head.1,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem selection_grants (a : Authority) (s : Cpu) (live : s.ms = none)
    (read : ∀ r off, (r,off) ∈ selectorReadBases → CanReadQ a (atWord s r off))
    (write : CanWriteQ a (atWord s .r12 0)) :
    selectorGrants a selectCycle s := by
  let load := [loadQ .rax (indexed .r13) 5]
  let first := selectWith (indexed .rsp) 4 .r15
  let second := selectWith (indexed .rsp 768) 8 .r14
  let third := selectWith (indexed .rbx) 4 .r11
  let fourth := selectWith (indexed .rbp) 5 .r10
  let store := [storeQ (indexed .r12) .rax 4]
  let p := execute load s
  let q := execute first p
  let r := execute second q
  let t := execute third r
  let u := execute fourth t
  have setup : p = _ := load_indexed s .rax .r13 0 5 live
  have pLive : p.ms = none := by rw [setup]; exact live
  obtain ⟨_,aKeep,_,aLive,_⟩ := select_with p .rsp .r15 0 4 pLive (by decide)
  obtain ⟨_,bKeep,_,bLive,_⟩ := select_with q .rsp .r14 768 8 aLive (by decide)
  obtain ⟨_,cKeep,_,cLive,_⟩ := select_with r .rbx .r11 0 4 bLive (by decide)
  obtain ⟨_,dKeep,_,_,_⟩ := select_with t .rbp .r10 0 5 cLive (by decide)
  have pp (x : GPR) (ne : x ≠ .rax) : p.regs.get x = s.regs.get x := by
    rw [setup,Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
  have qp (x : GPR) (na : x ≠ .rax) (nd : x ≠ .rdx) : q.regs.get x = s.regs.get x :=
    (aKeep x na nd).trans (pp x na)
  have rp (x : GPR) (na : x ≠ .rax) (nd : x ≠ .rdx) : r.regs.get x = s.regs.get x :=
    (bKeep x na nd).trans (qp x na nd)
  have tp (x : GPR) (na : x ≠ .rax) (nd : x ≠ .rdx) : t.regs.get x = s.regs.get x :=
    (cKeep x na nd).trans (rp x na nd)
  have up (x : GPR) (na : x ≠ .rax) (nd : x ≠ .rdx) : u.regs.get x = s.regs.get x :=
    (dKeep x na nd).trans (tp x na nd)
  have g0 : selectorGrants a load s :=
    singleton_read a s _ _ (observed_load s .rax .r13 0 5) (read .r13 0 (by decide))
  have g1 : selectorGrants a first p := with_grants a p .rsp .r15 0 4 (by
    unfold atWord
    rw [pp .rsp (by decide),pp .rcx (by decide)]
    exact read .rsp 0 (by decide))
  have g2 : selectorGrants a second q := with_grants a q .rsp .r14 768 8 (by
    unfold atWord
    rw [qp .rsp (by decide) (by decide),qp .rcx (by decide) (by decide)]
    exact read .rsp 768 (by decide))
  have g3 : selectorGrants a third r := with_grants a r .rbx .r11 0 4 (by
    unfold atWord
    rw [rp .rbx (by decide) (by decide),rp .rcx (by decide) (by decide)]
    exact read .rbx 0 (by decide))
  have g4 : selectorGrants a fourth t := with_grants a t .rbp .r10 0 5 (by
    unfold atWord
    rw [tp .rbp (by decide) (by decide),tp .rcx (by decide) (by decide)]
    exact read .rbp 0 (by decide))
  have g5 : selectorGrants a store u := singleton_write a u _ _ (observed_store u .r12 .rax 4) (by
    unfold atWord
    rw [up .r12 (by decide) (by decide),up .rcx (by decide) (by decide)]
    exact write)
  have shape : selectCycle = load ++ (first ++ (second ++ (third ++ (fourth ++ (store ++ selectTail))))) := rfl
  rw [shape]
  refine (selector_grants_append _ load _ s).mpr ⟨g0,?_⟩
  refine (selector_grants_append _ first _ p).mpr ⟨g1,?_⟩
  refine (selector_grants_append _ second _ q).mpr ⟨g2,?_⟩
  refine (selector_grants_append _ third _ r).mpr ⟨g3,?_⟩
  refine (selector_grants_append _ fourth _ t).mpr ⟨g4,?_⟩
  refine (selector_grants_append _ store _ u).mpr ⟨g5,?_⟩
  exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

def selectEvents (s : Cpu) : Nat → List Event
  | 0 => []
  | n+1 => selectEvents s n ++ selectorEvents selectCycle (selectionCPU n s)

theorem select_path {base : Val} (c : Invocation base) {s : Cpu}
    (ready : SelectorReady s) (loc : s.rip = base+1784#64) (images : Placed c.cpu s)
    (read : ∀ r off, (r,off) ∈ selectorReadBases → ∀ i : Fin 36,
      CanReadQ c.authority (s.regs.get r+off+BitVec.ofNat 64 (8 * i.val)))
    (write : ∀ i : Fin 36, CanWriteQ c.authority (s.regs.get .r12+BitVec.ofNat 64 (8 * i.val)))
    (n : Nat) (fits : n ≤ 36) :
    LinkedReplay (family base) c.authority s (selectEvents s n) (selectionCPU n s) := by
  have rights : CodeAuthority selectedInstructions base c.authority := by
    simpa only [Image.addr,c.pc] using c.codeRights .wrapper
  have mapped : loaded selectedInstructions base s := by
    simpa only [Image.addr,c.pc] using images.images .wrapper
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let prev := selectionCPU n s
    have former := ih (by omega)
    have facts := selector_loop s ready n (by omega)
    have here : prev.rip = base+1784#64 := by rw [show prev.rip = _ from facts.pc,if_neg (by omega : n ≠ 36),loc]
    have next := selection_step prev facts.live (by rw [here,← loc]; exact ready.canonicalPC)
    have reads (r : GPR) (off : Val) (inList : (r,off) ∈ selectorReadBases) : CanReadQ c.authority (atWord prev r off) := by
      have allowed : r ∈ ([.r13,.rsp,.rbx,.rbp] : List GPR) := by
        simp only [selectorReadBases,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at inList
        rcases inList with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
      have keeps : prev.regs.get r = s.regs.get r := by
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at allowed
        rcases allowed with rfl | rfl | rfl | rfl <;> exact facts.kept _ (by decide) (by decide) (by decide)
      unfold atWord
      rw [keeps,facts.index,show s.regs.get r+BitVec.ofNat 64 (8 * n)+off =
        s.regs.get r+off+BitVec.ofNat 64 (8 * n) by bv_omega]
      exact read r off inList ⟨n,by omega⟩
    have writes : CanWriteQ c.authority (atWord prev .r12 0) := by
      unfold atWord
      rw [facts.kept _ (by decide) (by decide) (by decide),facts.index,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      exact write ⟨n,by omega⟩
    exact former.append (selector_replay exact_replay_selectors.2.2.2.2.2.1 here
      (former.keeps_code rights mapped) rights (selection_grants _ _ facts.live reads writes) next.live)

end Crypto.BlsG2Add.X86_64
