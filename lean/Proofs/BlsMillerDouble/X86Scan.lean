import Proofs.BlsMillerDouble.X86Frame
import Proofs.BlsMillerDouble.X86Test

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3800000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX wrapperEvents wrapper_events_append
  scanInit scanCode scanned testWord compare zeroTest zero_split fold_effect start_effect scan_effect)
open Crypto.BlsMiller (Layout Inputs)
open Crypto.BlsMiller.X86_64 (Path Context checkFragment wrapper_replay)
open Crypto.BlsFp6Neg (readFp2)

private theorem one_grant (auth : Authority) (write : Bool) (addr : Val)
    (rights : ∀ j < 8, X86.canonical (addr+BitVec.ofNat 64 j) = true ∧
      (if write then auth.writable else auth.readable) (addr+BitVec.ofNat 64 j)) :
    ∀ a ∈ ([⟨write,addr,8⟩] : List DataAccess), ∀ p, DataByte a p →
      X86.canonical p = true ∧ (if a.write then auth.writable p else auth.readable p) := by
  intro a present p inside
  obtain rfl := List.mem_singleton.mp present
  obtain ⟨j,range,rfl⟩ := inside
  cases write <;> exact rights j range

variable [FeatureProfile]

private theorem scan_grants (auth : Authority) (s : Cpu) (n : Nat) (live : s.ms = none)
    (rights : ∀ j < 8*n, X86.canonical (s.regs.get .rcx+BitVec.ofNat 64 j) = true ∧
      auth.readable (s.regs.get .rcx+BitVec.ofNat 64 j)) :
    DataGrants auth (List.replicate n testWord).flatten s := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,data_grants_append]
    refine ⟨⟨⟨_,rfl,?_⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩
    · apply one_grant
      intro j small
      simpa [fromReg,Ea.addr,Ea.offset] using rights j (by omega)
    apply ih _ (by rw [fold_effect s live]; exact live)
    intro j fit
    have addr : (execute testWord s).regs.get .rcx = s.regs.get .rcx+8#64 := by
      rw [fold_effect s live,Regs.get_set_same]
    rw [addr, show 8#64 = BitVec.ofNat 64 8 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact rights (8+j) (by omega)

omit [FeatureProfile] in
private theorem scan_word_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents testWord s = wrapperEvents testWord t := by
  have observed (q : Cpu) (live : q.ms = none) :
      wrapperEvents testWord q =
        [(q.rip, testWord[0]!, [⟨false, q.regs.get .rcx,8⟩]), (q.rip+3#64,testWord[1]!,[])] := by
    simp [wrapperEvents,testWord,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset, Size.bytes]
    change (step ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rcx 0)),3⟩ q).rip = q.rip+3#64
    rw [step_or_reg_op (s := q) (len := 3) .q .rax false (.mem (fromReg .rcx 0)) (show Live q from live) rfl]
  rw [observed s ls,observed t lt,pc,address]

private theorem scan_words_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rcx = t.regs.get .rcx)
    (ls : s.ms = none) (lt : t.ms = none) (n : Nat) :
    wrapperEvents (List.replicate n testWord).flatten s = wrapperEvents (List.replicate n testWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.flatten_cons,wrapper_events_append,scan_word_public pc address ls lt]
    have x := fold_effect s ls
    have y := fold_effect t lt
    rw [ih (s := execute testWord s) (t := execute testWord t) (by rw [x,y,pc]) (by rw [x,y,Regs.get_set_same,Regs.get_set_same,address])
      (by rw [x]; exact ls) (by rw [y]; exact lt)]

theorem zero_public {s t : Cpu} (pc : s.rip = t.rip) (address : s.regs.get .rbp = t.regs.get .rbp)
    (ls : s.ms = none) (lt : t.ms = none) : wrapperEvents zeroTest s = wrapperEvents zeroTest t := by
  have start (q : Cpu) (live : q.ms = none) :
      wrapperEvents scanInit q =
        [(q.rip,scanInit[0]!,[]),(q.rip+7#64,scanInit[1]!,[])] := by
    simp [wrapperEvents,scanInit,Crypto.P256.ModAdd.X86_64.dataAccesses,Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess,step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, fromReg]
  have x := scan_effect s ls
  have y := scan_effect t lt
  have endPC : (scanned s).rip = (scanned t).rip := by rw [x.pc,y.pc,pc]
  have words := scan_words_public
    (s := execute scanInit s) (t := execute scanInit t)
    (by rw [start_effect _ ls,start_effect _ lt,pc])
    (by rw [start_effect _ ls,start_effect _ lt]; simp [Regs.get_set_ne, Regs.get_set_same, address])
    (by rw [start_effect _ ls]; exact ls) (by rw [start_effect _ lt]; exact lt) 12
  rw [zero_split,wrapper_events_append,wrapper_events_append,
    show execute scanCode s = scanned s from rfl,show execute scanCode t = scanned t from rfl,
    show scanCode = scanInit ++ (List.replicate 12 testWord).flatten from rfl,
    wrapper_events_append,wrapper_events_append,start _ ls,start _ lt,pc,words]
  change _ ++ [((scanned s).rip,compare,[])] = _ ++ [((scanned t).rip,compare,[])]
  rw [endPC]

def scan := zeroTest ++ [skip]
def routed (s : Cpu) := step skip (tested s)
def scanEvents (s : Cpu) := wrapperEvents scan s

variable {start s : Cpu} {a : Authority} {l : Layout} {own : Nat}

theorem zero_grants (r : Ready start a l own s 343) : DataGrants a zeroTest s := by
  rw [zero_split, data_grants_append, scanCode, data_grants_append]
  refine ⟨⟨⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩,?_⟩,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
  have live := r.live
  apply scan_grants _ _ 12 (by rw [start_effect _ live]; exact live)
  intro j fit
  have src : (execute scanInit s).regs.get .rcx = l.t+192#64 := by
    rw [start_effect _ live,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,r.pointers.point]
  rw [src,show 192#64 = BitVec.ofNat 64 192 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact r.ctx.memory.reads _ (.inr (.inl (caller_region_contains_offset _
    (r.ctx.bounds.space.toExtents.bank .state (by decide)) _ (by change 192+j < 288; omega))))

theorem scan_checked : checkFragment false 343 scan = true := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> decide +kernel

theorem scan_path (r : Ready start a l own s 343) {m : Arm64.Memory}
    (h : Inputs l m) (z : readFp2 (byteView s.mem) (l.t + 192#64) = readFp2 m (l.t + 192#64)) :
    Path false start a s (scanEvents s) (routed s) ∧
    Ready start a l own (routed s) (if infinity l m then 963 else 445) ∧
    (routed s).mem = s.mem ∧ (scanEvents s).length = scan.length := by
  have fits : 963 < Crypto.Keccak256.byteLength (bytes hasADX) := by
    cases ‹FeatureProfile› with
    | mk fast => cases fast <;> decide +kernel
  have target : X86.canonical (start.rip + 963#64) = true :=
    ((r.ctx.codeRights (.piece .main ())).code 963 fits).1
  obtain ⟨pc,live,mem⟩ := route s r.live r.pointers h z (base:=start.rip) r.pc target
  have same : execute scan s = routed s := by rw [scan,execute_append]; rfl
  have grants : DataGrants a scan s := by
    rw [scan,data_grants_append]
    exact ⟨zero_grants r,⟨[],rfl,by simp⟩,trivial⟩
  obtain ⟨_,run,len,rfl⟩ := wrapper_replay scan_checked r.pc
    (r.ctx.code (.piece .main ())) (r.ctx.codeRights (.piece .main ())) grants
    (by rw [same]; exact live)
  have ptr : Pointers l (routed s) := by
    obtain ⟨p,ok,here,_⟩ := test_frame s r.live r.pointers
    have addr : (tested s).rip + 6#64 + 518#64 = start.rip + 963#64 := by
      rw [here,r.pc]; simp [BitVec.add_assoc]
    unfold routed skip
    rw [step_jcc _ _ (show Live (tested s) from ok) (by intro _; rwa [addr])]
    exact ⟨p.point,p.affine,p.scalar,p.line,p.work,p.sp⟩
  refine ⟨?_,⟨?_,r.aligned,ptr,?_,live⟩,mem,len⟩
  · rw [same] at run
    rw [← List.append_nil (scanEvents s)]
    exact Path.piece .main run (.nil _)
  · apply r.ctx.advance
    intro p _
    unfold routed
    rw [mem]
  · unfold routed
    rw [pc]
    cases infinity l m <;> rfl

theorem scan_public {other t : Cpu} {b : Authority}
    (pc : start.rip = other.rip) (r : Ready start a l own s 343) (q : Ready other b l own t 343) :
    scanEvents s = scanEvents t := by
  have eq : s.rip = t.rip := by rw [r.pc,q.pc,pc]
  have same : (tested s).rip = (tested t).rip := by
    rw [(test_frame s r.live r.pointers).2.2.1,(test_frame t q.live q.pointers).2.2.1,eq]
  rw [scanEvents,scanEvents,scan,wrapper_events_append,wrapper_events_append,
    zero_public eq (r.pointers.point.trans q.pointers.point.symm) r.live q.live]
  change _ ++ [((tested s).rip,skip,[])] = _ ++ [((tested t).rip,skip,[])]
  rw [same]

#print axioms zero_public
#print axioms zero_grants
#print axioms scan_checked
#print axioms scan_path
#print axioms scan_public

end Crypto.BlsMillerDouble.X86_64
