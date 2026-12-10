import Proofs.Ed25519ScalarReduce.X86Multiply
import Proofs.Ed25519ScalarAdd.X86Equal

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd (addLimbs selectLimbs)
open Crypto.P256.ModAdd.X86_64 (coreClobbered readLimbs writeLimbs)
open Crypto.X86_64 (Event byteView)

theorem scalar_add_form {i : Instr} (form : Crypto.Ed25519.ScalarAdd.X86_64.LocalForm i) :
    Crypto.P256.ModAdd.X86_64.LocalForm i := by
  cases form with
  | scalar h => exact .scalar h
  | select c d src width unlocked shape => exact .select c d src width unlocked shape
  | selectRegister c d src width shape => exact .selectRegister c d src width shape

theorem lift_addition {base : Val} {authority : Authority} {s out : Cpu} {ops : List Instr} {events}
    (run : Crypto.Ed25519.ScalarAdd.X86_64.Replay Text.addition.bytes (Text.addition.address base) authority s ops events out) :
    LinkedRun base authority s events out := by
  induction run with
  | nil => exact .nil _
  | @step before _ _ _ _ _ live fetched legal seen grants _ tail =>
    have generic := scalar_add_form legal
    have recognized := observes_local (s := before) (.base generic)
    rw [Crypto.Kzg.FrMul.X86_64.base_accesses _ _ generic] at recognized
    exact .step (r := Text.addition) live fetched (.ordinary (.base generic)) (recognized.trans seen) grants tail

def additionWords (s : Cpu) :=
  let a := readLimbs s.mem (s.regs.get .rdi)
  let b := readLimbs s.mem (s.regs.get .rsi)
  let m := readLimbs s.mem (s.regs.get .rdx)
  (addLimbs a b, selectLimbs a b m)

structure AdditionEffect (s out : Cpu) : Prop where
  memory : byteView out.mem =
    writeLimbs (writeLimbs (byteView s.mem) (s.regs.get .rcx) (additionWords s).1.1)
      (s.regs.get .rcx) (additionWords s).2
  live : out.ms = none
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ r ∉ .rsp :: coreClobbered, out.regs.get r = s.regs.get r

theorem addition_body {base : Val} {parent : Authority}
    (c : Crypto.Ed25519.ScalarAdd.X86_64.Invocation Text.addition.bytes 136 (Text.addition.address base))
    (bounded : c.authority = childAuthority parent
      (Crypto.Ed25519.ScalarAdd.X86_64.scopeAt Text.addition.bytes 136 (Text.addition.address base) c.cpu)) :
    let out := execute Crypto.Ed25519.ScalarAdd.X86_64.code c.cpu
    ∃ events, LinkedRun base parent c.cpu events out ∧ AdditionEffect c.cpu out ∧
      events.length = Crypto.Ed25519.ScalarAdd.X86_64.code.length := by
  have ready := Crypto.Ed25519.ScalarAdd.X86_64.serial_effect c.cpu c.live
    (fun j => c.outside _ c.modulus.extent c.resultModulus j (Nat.lt_of_lt_of_le j.isLt c.modulusLength))
    (fun j => c.outside _ c.link.extent c.resultLink j j.isLt) c.returnCanonical
  have cursor : c.cpu.rip = Text.addition.address base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := Crypto.Ed25519.ScalarAdd.X86_64.fragment_replay
    Crypto.Ed25519.ScalarAdd.X86_64.image_checked cursor c.image c.codeAuthority
    (Crypto.Ed25519.ScalarAdd.X86_64.data_grants c.windows Crypto.Ed25519.ScalarAdd.X86_64.operands_checked ready.2.1) ready.2.1
  have linked := lift_addition (base := base) replay
  rw [bounded] at linked
  obtain ⟨memory, running, returns, stack, _, saved⟩ := ready
  exact ⟨events, widen_linked linked, ⟨memory, running, returns, stack, saved⟩, replay.event_count⟩

end Crypto.Ed25519.ScalarReduce.X86_64
