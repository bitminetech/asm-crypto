import Proofs.BlsG2Uncompress.X86CallerABI
import Proofs.BlsG2Uncompress.InfinityFrame

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

open Crypto.BlsG2Double (pointRegion)
open Crypto.HMACSHA256.X86_64 (savedBase)

structure SafeStore (base : Val) (r : Authority) (s : Cpu) : Prop where
  store : StoreArea base r s
  restore : ReturnAccess r s
  apart : ∀ i ≤ 6, ∀ j : Fin 8, ¬(pointRegion (s.regs.get .rbp)).Contains
    (s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val)

theorem TailFacts.restore (h : TailFacts a s) (ret : ReturnAccess ra a) : ReturnAccess ra s := by
  constructor
  · rw [h.memory, h.stack]; exact ret.target
  · rw [h.stack]; exact ret.reads

theorem SafeStore.after_tail (safe : SafeStore base ra a) (h : TailFacts a s) :
    SafeStore base ra s := by
  refine ⟨⟨safe.store.src, ?_, ?_, ?_, safe.store.read, ?_⟩, h.restore safe.restore, ?_⟩
  · rw [h.output]; exact safe.store.dest
  · rw [h.output]; exact safe.store.sep
  · rw [h.memory]; exact safe.store.literal
  · rw [h.output]; exact safe.store.write
  · rw [h.stack, h.output]; exact safe.apart

def SavedAreaIntact (s t : Cpu) : Prop :=
  ∀ i ≤ 6, t.mem.readSize .q (s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i)) =
    s.mem.readSize .q (s.regs.get .rsp + 408#64 + BitVec.ofNat 64 (8 * i))

theorem SafeStore.guarantees (safe : SafeStore base ra s) (pc : s.rip = base + 0x88#64)
    (live : s.ms = none) (target : X86.canonical (base + 0x5ac#64) = true) :
    ReturnAccess ra (infinityJumped s) ∧ SavedAreaIntact s (infinityReturned s) := by
  have store := (store_effect safe.store pc live).2
  have jump := jump_effect_at _ store.pc store.live target
  have keep : SavedAreaIntact s (infinityStored s) := by
    intro i hi
    rw [byteView_read64, byteView_read64, store.memory]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    exact infinity_stores_outside _ _ _ _ safe.store.dest (safe.apart i hi j)
  have restore : ReturnAccess ra (infinityJumped s) := by
    constructor
    · have link : (infinityStored s).mem.readSize .q (s.regs.get .rsp + 408#64 + 48#64) =
          s.mem.readSize .q (s.regs.get .rsp + 408#64 + 48#64) := keep 6 (by decide)
      rw [infinityJumped, jump]
      dsimp only
      rw [store.stack, link]
      exact safe.restore.target
    · rw [infinityJumped, jump]
      dsimp only
      rw [store.stack]
      exact safe.restore.reads
  have running : (infinityJumped s).ms = none := by rw [infinityJumped, jump]; exact store.live
  have mem : (infinityReturned s).mem = (infinityStored s).mem := by
    rw [infinityReturned, (return_effect true _ running restore.target).2.2.2.1, infinityJumped, jump]
  exact ⟨restore, fun i hi => by rw [mem]; exact keep i hi⟩

theorem accepted_abi (h : Started fast base a s) (live : a.ms = none)
    (result : AcceptedInfinity s t) (facts : TailFacts s b) (keep : SavedAreaIntact b t) :
    CallerABI a t := by
  apply h.abi live result.restored result.stack result.live
  intro i hi
  have memory := keep i hi
  rw [facts.stack, facts.memory, h.stack, show a.regs.get .rsp - 456#64 + 408#64 = savedBase a by
    unfold savedBase; bv_omega] at memory
  exact memory

theorem TailEntry.accept (c : TailEntry fast base ra rb s t) (ok : tailOK s = true)
    (target : X86.canonical (base + 0x5ac#64) = true)
    (left : SafeStore base ra s) (right : SafeStore base rb t)
    (ha : Started fast base a s) (hb : Started fast base b t)
    (la : a.ms = none) (lb : b.ms = none) :
    ∃ ev, LinkedReplay (profileWrapperFamily fast base) ra s ev (acceptsInfinity s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t ev (acceptsInfinity t) ∧ ev.length = 114 ∧
      AcceptedInfinity s (acceptsInfinity s) ∧ AcceptedInfinity t (acceptsInfinity t) ∧
      CallerABI a (acceptsInfinity s) ∧ CallerABI b (acceptsInfinity t) := by
  obtain ⟨_, _, _, _, cur, x, y⟩ :=
    profile_paired_scan_and_tail c.cursor c.ea c.eb c.invalid c.finite c.stack c.output
  rw [ok] at cur
  have sa := left.after_tail x
  have sb := right.after_tail y
  have p := sa.guarantees cur.pcA cur.liveA target
  have q := sb.guarantees cur.pcB cur.liveB target
  obtain ⟨_, ea, eb, n, da, db⟩ :=
    profile_paired_valid_infinity_scan_return c ok target sa.store sb.store p.1 q.1
  exact ⟨_, ea, eb, n, da, db, accepted_abi ha la da x p.2, accepted_abi hb lb db y q.2⟩

#print axioms TailFacts.restore
#print axioms SafeStore.after_tail
#print axioms SafeStore.guarantees
#print axioms accepted_abi
#print axioms TailEntry.accept

end Crypto.BlsG2Uncompress.X86_64
