import Proofs.Secp256k1ECDH.X86PublicGate

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.HMACSHA256.X86_64 (returnSlots popInstruction releaseFrame release_step)
open Crypto.Kzg.FrMul.X86_64 (restore_observe observe)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

private theorem pops_trace (slots : List (GPR × Nat)) (s : Cpu) :
    parentTrace (slots.map popInstruction ++ [returnInstr]) s =
      observe (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    obtain ⟨reg, len⟩ := slot
    simp only [List.map_cons, List.cons_append, parentTrace, observe, ih]
    rfl

theorem restore_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace restoreCode s = parentTrace restoreCode t := by
  have samePC : (releaseFrame s 296#64 7).rip = (releaseFrame t 296#64 7).rip :=
    congrArg (fun p => p + BitVec.ofNat 64 7) pc
  have sameSP : (releaseFrame s 296#64 7).regs.get .rsp = (releaseFrame t 296#64 7).regs.get .rsp := by
    simp only [releaseFrame, Regs.get_set_same, sp]
  let add : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 296#64), 7⟩
  change parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) s =
    parentTrace (add :: (returnSlots.map popInstruction ++ [returnInstr])) t
  have operational (cpu : Cpu) (running : cpu.ms = none) : step add cpu = releaseFrame cpu 296#64 7 :=
    release_step _ _ _ running
  have seen (cpu : Cpu) : observes cpu add = some [] := rfl
  simp only [parentTrace, operational s liveS, operational t liveT, seen, Option.getD_some, pc]
  rw [pops_trace, pops_trace, restore_observe returnSlots (s := releaseFrame s 296#64 7)
    (t := releaseFrame t 296#64 7) liveS liveT samePC sameSP (by decide +kernel)]

theorem rejected_pair {base : Val} {a b : Authority} {s t : Cpu}
    [Prefix s] (c : Entry base a s) [Prefix t] (d : Entry base b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (start : prefixEvents s = prefixEvents t)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    ∃ events, LinkedReplay (family base) a s events (rejected s) ∧
      LinkedReplay (family base) b t events (rejected t) ∧ Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨left, lr⟩ := rejected_replay c badS
  obtain ⟨right, rr⟩ := rejected_replay d badT
  have es := enter_native c
  have et := enter_native d
  have gs := native_gate c
  have gt := native_gate d
  have epc : (entered s).rip = (entered t).rip := es.pc.trans et.pc.symm
  have gatePC := (rejected_returns c badS).1.trans (rejected_returns d badT).1.symm
  have gateSP : (tested s).regs.get .rsp = (tested t).regs.get .rsp := by
    rw [gs.stack, gt.stack, es.stack, et.stack, sp]
  have trace : (prefixEvents s ++ parentTrace gate (entered s)) ++ parentTrace restoreCode (tested s) =
      (prefixEvents t ++ parentTrace gate (entered t)) ++ parentTrace restoreCode (tested t) := by
    rw [start, gate_public epc es.live et.live,
      restore_public gatePC gateSP gs.live gt.live]
  exact ⟨_, left, trace.symm ▸ right, lr, rr⟩

end Crypto.Secp256k1.ECDH.X86_64
