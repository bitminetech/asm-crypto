import Proofs.Ed25519FePow.X86Contract
import Proofs.Ed25519FePow.X86RoundMath

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.X86_64 (fieldAt powerSquareEntry powerProductEntry)
open Crypto.Poly1305.X86_64 (callerStack)
open EthLib.Base.ByteOrder (ofLE)

structure Powered {base : Val} (call : Invocation base) : Prop where
  path : LinkedPath base call.auth call.cpu (powerFinished base call.cpu)
  loop : LinkedPath base (loopAuthority call.auth ((powerEntered call.cpu).regs.get .rsp))
    (powerEntered call.cpu) (powerFinished base call.cpu)
  placements : ∀ n < 255, RoundRun base (loopAuthority call.auth ((powerEntered call.cpu).regs.get .rsp))
    (powerLoop base (powerEntered call.cpu) n) ⟨254 - n, by omega⟩ (ofLE (fieldAt call.cpu (call.cpu.regs.get .rsi)))
  loopLive : ∀ n ≤ 255, (powerLoop base (powerEntered call.cpu) n).ms = none
  entryStack : (powerEntered call.cpu).regs.get .rsp = callerStack call.cpu 72#64
  pc : (powerFinished base call.cpu).rip = base + 162#64
  live : (powerFinished base call.cpu).ms = none
  stack : (powerFinished base call.cpu).regs.get .rsp = callerStack call.cpu 72#64
  destination : (powerFinished base call.cpu).regs.get .rbx = call.cpu.regs.get .rdx
  rounds : RoundInputs base (loopAuthority call.auth ((powerEntered call.cpu).regs.get .rsp)) (powerEntered call.cpu)
    (fieldAt call.cpu (call.cpu.regs.get .rdi)) (ofLE (fieldAt call.cpu (call.cpu.regs.get .rsi)))

private theorem LinkedPath.widen {base auth other s t} (path : LinkedPath base auth s t)
    (write : ∀ p, auth.writable p → other.writable p) (read : ∀ p, auth.readable p → other.readable p)
    (exec : ∀ p, auth.executable p → other.executable p) : LinkedPath base other s t := by
  obtain ⟨events, ran⟩ := path
  exact ⟨events, ran.weaken write read exec⟩

set_option maxRecDepth 8192 in
theorem run_power {base : Val} (call : Invocation base) : Powered call := by
  let s := call.cpu
  let initial := powerEntered s
  let exponent := ofLE (fieldAt s (s.regs.get .rsi))
  let auth := loopAuthority call.auth (initial.regs.get .rsp)
  have front := run_entry call.entryMemory
  have setup := setup_from_caller s call.live call.inputApart
  have table := call.entry_loop_table front
  have memory := restrict_memory (call.entry_loop_memory front)
  have state := loop_state memory table front.pc front.live front.counter
  have ready (n : Nat) (bound : n < 255) := loop_round memory table front.pc front.live front.counter n bound
  have values (n : Nat) (bound : n < 255) :=
    round_math (memory_after memory (state n (by omega)).path (state n (by omega)).stack)
      (state n (by omega)).live (ready n bound)
  have same (n : Nat) (bound : n ≤ 255) :
      let now := powerLoop base initial n
      fieldAt now (now.regs.get .rsp) = fieldAt s (s.regs.get .rdi) := by
    induction n with
    | zero => exact setup.input
    | succ n ih => exact (values n (by omega)).kept.trans (ih (by omega))
  have branch (n : Nat) (bound : n < 255) (yes : exponent.testBit (254 - n) = true) :=
    (ready n bound).selected.product (by
      have bit : (ofLE (fieldAt call.cpu (call.cpu.regs.get .rsi))).testBit (254 - n) = true := yes
      simpa only [bit, if_true, Crypto.Ed25519.PublicKey.X86_64.takesProduct] using (ready n bound).probe.probe.pc)
  have math : RoundInputs base auth initial (fieldAt s (s.regs.get .rdi)) exponent :=
    ⟨setup.one, fun n bound => (ready n bound).probe.square.mul, fun n bound => (values n bound).square,
      fun n bound => (values n bound).probe, fun n bound => (values n bound).skipped,
      fun n bound yes => (branch n bound yes).mul,
      fun n bound yes => by
        have binding := (values n bound).product yes
        rw [same n (by omega)] at binding
        exact binding,
      fun n bound => (values n bound).latch⟩
  have finish := state 255 (by decide)
  have startPath := front.path.linked.widen (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  have endPath := finish.path.widen (fun _ w => w.1) (fun _ r => r) (fun _ x => x)
  exact ⟨startPath.trans endPath, finish.path, ready, (fun n bound => (state n bound).live), front.stack, finish.pc, finish.live, finish.stack.trans front.stack,
    finish.output.trans setup.target, math⟩

end Crypto.Ed25519.FePow.X86_64
