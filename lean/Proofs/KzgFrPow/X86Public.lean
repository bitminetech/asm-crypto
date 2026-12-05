import Proofs.KzgFrPow.X86Finish
import Proofs.KzgFrInverse.X86Public
import Proofs.KzgFrInverse.X86OnePublic

noncomputable section

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.X86_64

open Crypto.Kzg.FrInverse.X86_64
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append pure_observe)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction call_push_step)
open EthLib.Cryptography.Bls (Fr)

structure SamePublic {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (a b : Invocation base nativeScope) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  input : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  exponent : a.cpu.regs.get .rdx = b.cpu.regs.get .rdx
  bits : (exponentAt a.cpu).value = (exponentAt b.cpu).value
  output : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)

theorem SamePublic.slots {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    totalStack a.cpu = totalStack b.cpu := congrArg (fun p => Crypto.HMACSHA256.stackRegion p 168) same.stack

theorem SamePublic.accumulator {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    (accumulatorSlot a.cpu).base = (accumulatorSlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 48 32).base) same.slots

theorem SamePublic.base_copy {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    (copySlot a.cpu).base = (copySlot b.cpu).base :=
  congrArg (fun r : Crypto.Baseline.Region => (Crypto.HMACSHA256.regionSlice r 80 32).base) same.slots

private theorem input_copy_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    publicEvents basePrep (savedPowerFrame a.cpu) = publicEvents basePrep (savedPowerFrame b.cpu) := by
  have argS := setup_pointers a.pc a.live
  have bs := setup_pointers b.pc b.live
  have head : publicEvents copyInputCursors (savedPowerFrame a.cpu) = publicEvents copyInputCursors (savedPowerFrame b.cpu) := by
    apply pure_observe (pc := argS.framePC.trans bs.framePC.symm) (liveS := argS.copiesLive) (liveT := bs.copiesLive)
    · intro i hit s
      simp only [copyInputCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl | rfl <;> rfl
    · decide +kernel
  have tail : publicEvents copies (baseCopyInput a.cpu) = publicEvents copies (baseCopyInput b.cpu) := by
    rw [copy_trace _ _ argS.copiesLive, copy_trace _ _ bs.copiesLive, argS.copiesPC, bs.copiesPC, argS.src, bs.src, argS.dst, bs.dst,
      show (inputArea a.cpu).base = (inputArea b.cpu).base from same.input, same.base_copy]
  rw [basePrep, publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

private theorem one_ready {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    (baseCopied c.cpu).rip = powerBase base + 0x54#64 ∧ (baseCopied c.cpu).ms = none := by
  have setup := setup_pointers c.pc c.live
  have facts := copy_effect (baseCopyInput c.cpu) setup.copiesLive
  refine ⟨?_, facts.live⟩
  change (execute copies (baseCopyInput c.cpu)).rip = _
  rw [facts.pc, setup.copiesPC, BitVec.add_assoc]
  rfl

private theorem one_copy_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    publicEvents onePrep (baseCopied a.cpu) = publicEvents onePrep (baseCopied b.cpu) := by
  have argS := setup_pointers a.pc a.live
  have bs := setup_pointers b.pc b.live
  let addressOps : List Instr := [locateOne, setAccumulator]
  have pref : publicEvents addressOps (baseCopied a.cpu) = publicEvents addressOps (baseCopied b.cpu) := by
    apply pure_observe (pc := (one_ready a).1.trans (one_ready b).1.symm) (liveS := argS.oneLive) (liveT := bs.oneLive)
    · intro i hit s
      simp only [addressOps, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · decide +kernel
  have middle := copy_one_public argS.oneLive bs.oneLive (argS.onePC.trans bs.onePC.symm)
    (argS.oneSrc.trans bs.oneSrc.symm) (argS.oneDst.trans (same.accumulator.trans bs.oneDst.symm))
  have pcA : (oneCopied a.cpu).rip = powerBase base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput a.cpu)).rip = _
    rw [inserted_pc, argS.onePC, BitVec.add_assoc]
    rfl
  have pcB : (oneCopied b.cpu).rip = powerBase base + 0x7d#64 := by
    change (insertedLiteral (oneCopyInput b.cpu)).rip = _
    rw [inserted_pc, bs.onePC, BitVec.add_assoc]
    rfl
  have tail : publicEvents [setBitIndex] (oneCopied a.cpu) = publicEvents [setBitIndex] (oneCopied b.cpu) := by
    change [((oneCopied a.cpu).rip, setBitIndex, ([] : List DataAccess))] =
      [((oneCopied b.cpu).rip, setBitIndex, [])]
    rw [pcA, pcB]
  have observations {c : Invocation base nativeScope} (live : (oneCopyInput c.cpu).ms = none) :
      publicEvents onePrep (baseCopied c.cpu) =
        (publicEvents addressOps (baseCopied c.cpu) ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
          publicEvents [setBitIndex] (oneCopied c.cpu) := by
    rw [onePrep, publicEvents_append, publicEvents_append, execute_append]
    change (_ ++ publicEvents copyOne (oneCopyInput c.cpu)) ++
      publicEvents [setBitIndex] (execute copyOne (oneCopyInput c.cpu)) = _
    rw [copies_one_effect _ live]
    rfl
  rw [observations argS.oneLive, observations bs.oneLive]
  exact congrArg₂ List.append (congrArg₂ List.append pref middle) tail

theorem initialize_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    initEvents a.cpu = initEvents b.cpu := by
  have argS := setup_pointers a.pc a.live
  have bs := setup_pointers b.pc b.live
  have frame := frame_public saveSlots 72 argS.entryLive bs.entryLive (argS.entryPC.trans bs.entryPC.symm)
    (by rw [argS.entrySP, bs.entrySP, same.slots])
  exact congrArg₂ List.append
    (congrArg₂ List.append frame (input_copy_public same))
    (one_copy_public same)

set_option maxRecDepth 8192 in
theorem body_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    bodyEvents a.cpu = bodyEvents b.cpu := by
  have argsA := setup_pointers a.pc a.live
  have argsB := setup_pointers b.pc b.live
  have expA : (initialized a.cpu).regs.get .rbp = (exponentArea a.cpu).base := argsA.scanExp
  have expB : (initialized b.cpu).regs.get .rbp = (exponentArea b.cpu).base := argsB.scanExp
  have exp := expA.trans (same.exponent.trans expB.symm)
  have eq : exponentAt a.cpu = exponentAt b.cpu := congrArg ExponentWords.ofNat same.bits
  let e := exponentAt a.cpu
  have left : RoundResources base a.authority (initialized a.cpu) e := a.initial_resources
  have right : RoundResources base b.authority (initialized b.cpu) e := by
    change RoundResources base b.authority (initialized b.cpu) (exponentAt a.cpu)
    rw [eq]
    exact b.initial_resources
  have scan := scan_public 255 (by decide) left right argsA.scanPC argsB.scanPC argsA.scanIndex argsB.scanIndex exp
  have sa := scan_for left argsA.scanPC 255 (by decide) argsA.scanIndex
  have sb := scan_for right argsB.scanPC 255 (by decide) argsB.scanIndex
  let n := rounds e.value 256
  let s := scanned e 256 (initialized a.cpu)
  let t := scanned e 256 (initialized b.cpu)
  have firstEvents : bodyEvents a.cpu = scanEvents e 256 (initialized a.cpu) ++ loopEventsFor e n s := rfl
  have secondEvents : bodyEvents b.cpu = scanEvents e 256 (initialized b.cpu) ++ loopEventsFor e n t := by
    unfold bodyEvents roundStart
    rw [← eq]
  rw [firstEvents, secondEvents, scan]
  by_cases zero : n = 0
  · rw [zero, loopEventsFor, loopEventsFor]
  · have bound : n ≤ 256 := rounds_le e.value 256
    have sum : n - 1 + 1 = n := by omega
    have indexS := sa.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have indexT := sb.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have pcS : s.rip = powerBase base + 0xa1#64 := by
      have pc : s.rip = powerBase base + (if n = 0 then 0xe0#64 else 0xa1#64) := sa.pc
      rwa [if_neg zero] at pc
    have pcT : t.rip = powerBase base + 0xa1#64 := by
      have pc : t.rip = powerBase base + (if n = 0 then 0xe0#64 else 0xa1#64) := sb.pc
      rwa [if_neg zero] at pc
    have frameStack : (initialized a.cpu).regs.get .rsp = (initialized b.cpu).regs.get .rsp := argsA.scanSP.trans (same.accumulator.trans argsB.scanSP.symm)
    have sp := sa.frame.stack.trans (frameStack.trans sb.frame.stack.symm)
    have ex := sa.frame.exp.trans (exp.trans sb.frame.exp.symm)
    have shared : RoundPointers s t := ⟨sp, ex⟩
    have values {u v : Cpu} (c : Invocation base nativeScope) (origin : u = initialized c.cpu) (st : ScanFrame u v) :
        (readLimbs v.mem (copyAddress v)).value = encodeValue (originalFr c.cpu) ∧
          (readLimbs v.mem (accumulator v)).value = encodeValue Fr.one := by
      rw [st.memory, show copyAddress v = copyAddress u from congrArg (· + 32#64) st.stack,
        show accumulator v = accumulator u from st.stack, origin]
      exact ⟨c.initial_words.2, c.initial_words.1⟩
    have va := values a rfl sa.frame
    have vb := values b rfl sb.frame
    have tail : loopEventsFor e (n - 1 + 1) s = loopEventsFor e (n - 1 + 1) t :=
      sa.resources.loop_public sb.resources pcS pcT shared (n - 1) (by omega) indexS indexT
        (originalFr a.cpu) (originalFr b.cpu) Fr.one Fr.one va.1 vb.1 va.2 vb.2
    rw [sum] at tail
    rw [tail]

theorem output_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    outputEvents a.cpu = outputEvents b.cpu := by
  have ar := a.output_ready
  have br := b.output_ready
  have av := a.body
  have bv := b.body
  have head : publicEvents resultCursors (bodyOutput a.cpu) = publicEvents resultCursors (bodyOutput b.cpu) := by
    apply pure_observe (pc := av.pc.trans bv.pc.symm) (liveS := ar.live) (liveT := br.live)
    · intro i hit s
      simp only [resultCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl <;> rfl
    · decide +kernel
  have pc : (outputReady a.cpu).rip = (outputReady b.cpu).rip :=
    (result_cursors _ av.resources.live).2.2.2.1.trans
      ((congrArg (· + 7#64) (av.pc.trans bv.pc.symm)).trans (result_cursors _ bv.resources.live).2.2.2.1.symm)
  have tail : publicEvents copies (outputReady a.cpu) = publicEvents copies (outputReady b.cpu) := by
    rw [copy_trace _ _ ar.live, copy_trace _ _ br.live, pc, ar.source, br.source, ar.target, br.target,
      same.accumulator, show (outputArea a.cpu).base = (outputArea b.cpu).base from same.output]
  rw [outputEvents, outputEvents, outputSetup, publicEvents_append, publicEvents_append]
  exact congrArg₂ List.append head tail

theorem trace_public {base : Val} {nativeScope : Cpu → Crypto.Baseline.BorrowScope} {a b : Invocation base nativeScope} (same : SamePublic a b) :
    serialEvents a.cpu = serialEvents b.cpu := by
  obtain ⟨ap, ax, al⟩ := a.output_regs
  obtain ⟨bp, bx, bl⟩ := b.output_regs
  have power := return_public 72#64 al bl (ap.trans bp.symm) (ax.trans (same.accumulator.trans bx.symm))
  exact congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (initialize_public same) (body_public same)) (output_public same)) power

end Crypto.Kzg.FrPow.X86_64
