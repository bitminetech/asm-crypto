import Proofs.Ed25519ScalarReduce.X86SumBorrow

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.ModAdd.X86_64 (coreClobbered readLimbs)
open Crypto.X86_64 (Event)

def afterSum (base : Val) (s : Cpu) : Cpu := execute Crypto.Ed25519.ScalarAdd.X86_64.code (sumEntry base s)

structure SumRun {base : Val} (call : Invocation base) (events : List Event) : Prop where
  path : LinkedRun base call.authority call.cpu events (afterSum base call.cpu)
  output : AdditionEffect (sumEntry base call.cpu) (afterSum base call.cpu)
  pc : (afterSum base call.cpu).rip = base + 160#64
  stack : (afterSum base call.cpu).regs.get .rsp = (snapshotRegion call.cpu).base
  live : (afterSum base call.cpu).ms = none
  resultPointer : (afterSum base call.cpu).regs.get .rbx = call.cpu.regs.get .rsi
  pool : (afterSum base call.cpu).regs.get .rbp = (poolRegion base).base

structure SumBounds (base : Val) (s : Cpu) : Prop where
  left : (readLimbs (sumEntry base s).mem ((snapshotRegion s).base + 64#64)).value <
    (readLimbs (sumEntry base s).mem (poolRegion base).base).value
  right : (readLimbs (sumEntry base s).mem ((snapshotRegion s).base + 96#64)).value <
    (readLimbs (sumEntry base s).mem (poolRegion base).base).value

private theorem sum_cpu_view {base : Val} (call : Invocation base) (args : SumArguments base call.cpu)
    {events} (path : LinkedRun base call.authority call.cpu events (sumEntry base call.cpu))
    (bounds : SumBounds base call.cpu) :
    (call.sum_child args path bounds.left bounds.right).cpu = sumEntry base call.cpu := rfl

private theorem sum_done_view {base : Val} (call : Invocation base) (args : SumArguments base call.cpu)
    {events} (path : LinkedRun base call.authority call.cpu events (sumEntry base call.cpu))
    (bounds : SumBounds base call.cpu) :
    execute Crypto.Ed25519.ScalarAdd.X86_64.code (call.sum_child args path bounds.left bounds.right).cpu =
      afterSum base call.cpu := rfl

attribute [local irreducible] afterSum beforeSum afterUpper

theorem Invocation.sum_run {base : Val} (call : Invocation base) (bounds : SumBounds base call.cpu) :
    ∃ events, SumRun call events := by
  obtain ⟨_, leading, args⟩ := call.sum_entry_path
  let pre := beforeSum base call.cpu
  let t := sumEntry base call.cpu
  let done := afterSum base call.cpu
  obtain ⟨_, path, effect, _⟩ := addition_body (base := base) (parent := call.authority)
    (call.sum_child args leading bounds.left bounds.right) rfl
  rw [sum_done_view call args leading bounds] at path effect
  rw [sum_cpu_view call args leading bounds] at path effect
  have result : AdditionEffect t done := effect
  have push := Site.sum.call_state base pre
  have word : t.mem.readSize .q (t.regs.get .rsp) = pre.rip + 5#64 := Site.sum.resume_word base pre
  have pc : done.rip = base + 160#64 := by
    rw [result.returns, word, args.cursor]
    bv_omega
  have stack : done.regs.get .rsp = (snapshotRegion call.cpu).base := by
    rw [result.stack, push.1]
    change pre.regs.get .rsp - 8#64 + 8#64 = _
    rw [BitVec.sub_add_cancel]
    exact args.stack
  have rb := result.saved .rbx (by classical simp [Crypto.P256.ModAdd.X86_64.coreClobbered])
  have bp := result.saved .rbp (by classical simp [Crypto.P256.ModAdd.X86_64.coreClobbered])
  exact ⟨_, ⟨leading.append path, result, pc, stack, result.live,
    rb.trans ((push.2.1 .rbx (by decide)).trans args.resultPointer),
    bp.trans ((push.2.1 .rbp (by decide)).trans args.pool)⟩⟩

end Crypto.Ed25519.ScalarReduce.X86_64
