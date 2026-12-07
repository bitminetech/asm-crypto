import Proofs.BlsFp2Sqrt.RISCVZero
import Proofs.BlsFp2Sqrt.RISCVCompareRun
import Proofs.BlsFp2Sqrt.RISCVContext

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Access pc_put pc_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations observations_append runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)

def zeroPacket : List Op := zeroBody ++ [zeroBranch]

def zeroEvents (pc ptr : Addr) : List (List Access) :=
  [[.fetch pc 4, .read ptr .double], [.fetch (pc+4#64) 4], [.fetch (pc+8#64) 2],
    [.fetch (pc+10#64) 2], [.fetch (pc+12#64) 4]]

private theorem zeroGrants (s : CPU) (read : (Access.read (s.reg 29) .double).permitted s.mem = true) :
    DataGrants zeroPacket s := by
  refine ⟨?_, rfl, rfl, rfl, rfl, trivial⟩
  change ((Access.read (s.reg 29 + 0#64) .double).permitted s.mem && true) = true
  rw [BitVec.add_zero, Bool.and_true]; exact read

private theorem zeroBodyTrace (s : CPU) :
    observations zeroBody s = (zeroEvents s.pc (s.reg 29)).take 4 := by
  let a := zeroLoad.step s
  let b := zeroOr.step a
  let d := (addImmediate 29 29 8#64 2).step b
  have pa : a.pc = s.pc+4#64 := rfl
  have pb : b.pc = a.pc+4#64 := rfl
  have pd : d.pc = b.pc+2#64 := rfl
  change [[Access.fetch s.pc 4, .read (s.reg 29+0#64) .double], [.fetch a.pc 4], [.fetch b.pc 2], [.fetch d.pc 2]] = _
  rw [pd, pb, pa, BitVec.add_zero]
  simp only [BitVec.add_assoc]
  rfl

theorem zero_observes (s : CPU) : observations zeroPacket s = zeroEvents s.pc (s.reg 29) := by
  unfold zeroPacket
  rw [observations_append, zeroBodyTrace]
  have branch : observations [zeroBranch] (runDecoded zeroBody s) = [[.fetch (s.pc+12#64) 4]] := by
    change [[Access.fetch (runDecoded zeroBody s).pc 4]] = _
    rw [(zero_body_effect s).pc]
  rw [branch]
  rfl

theorem zero_replay {base : Addr} (c : Invocation base) {s : CPU} (mapped : Mapped base s)
    (permitted : (Access.read (s.reg 29) .double).permitted s.mem = true) (pc : s.pc = base+156#64) :
    Replay riscvInstructions base s (zeroEvents s.pc (s.reg 29)) (zeroIteration s) := by
  have run := fragment_replay zero_image
    (show s.pc = base + BitVec.ofNat 64 156 from pc) (mapped.encoded .wrapper)
    (mapped.grants c .wrapper) (zeroGrants s permitted)
  change Replay riscvInstructions base s (observations zeroPacket s) (runDecoded zeroPacket s) at run
  rw [zero_observes, zeroPacket, run_append] at run
  exact run

def zeroMany : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => zeroMany n (zeroIteration s)

def zeroTrace (pc ptr : Addr) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroEvents pc ptr ++ zeroTrace pc (ptr+8#64) n

def ZeroReads (s : CPU) (n : Nat) : Prop :=
  ∀ i < n, (Access.read (s.reg 29 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true

theorem zero_linked {base : Addr} (c : Invocation base) {s : CPU}
    (mapped : Mapped base s) (n : Nat) (count : s.reg 7 = BitVec.ofNat 64 n)
    (small : n ≤ 6) (allowed : ZeroReads s n) (pc : s.pc = base+156#64) :
    Replay riscvInstructions base s (zeroTrace s.pc (s.reg 29) n) (zeroMany n s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    let next := zeroIteration s
    have firstGrant : (Access.read (s.reg 29) .double).permitted s.mem = true := by
      simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl, BitVec.add_zero] using allowed 0 (Nat.zero_lt_succ n)
    have first := zero_replay c mapped firstGrant pc
    have step : ZeroIter s next n := zero_iter s (by omega) count
    cases n with
    | zero => simpa only [zeroTrace, List.append_nil, zeroMany] using first
    | succ k =>
      have stay : next.pc = s.pc := step.pc.trans (if_neg (Nat.succ_ne_zero k))
      have bump (i : Nat) : 8#64 + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (8 * (i+1)) := by
        rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add, BitVec.add_comm]
      have after : ZeroReads next (k+1) := by
        intro i fits
        rw [step.work, step.memory, BitVec.add_assoc, bump]
        exact allowed (i+1) (by omega)
      have rest := ih (mapped_after first mapped) step.counter (by omega) after (stay.trans pc)
      change Replay _ _ _ (zeroTrace next.pc (next.reg 29) (k+1)) _ at rest
      rw [stay, step.work] at rest
      exact append_replays first rest

theorem zero_positive {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (count : s.reg 7 = 6#64) (allowed : ZeroReads s 6) (pc : s.pc = base+156#64) :
    Native c s (zeroTrace s.pc (s.reg 29) 6) (zeroMany 6 s) :=
  .segment (i := .wrapper) ctx.mapped ctx.scopePermissions wrapper_sail (zero_linked c ctx.mapped 6 count (by decide) allowed pc)

end Crypto.BlsFp2Sqrt.RISCV64
