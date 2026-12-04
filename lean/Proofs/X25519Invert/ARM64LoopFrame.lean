import Proofs.X25519Invert.ARM64Entry

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.X25519.Mul.ARM64 (SerialResult stackImage scratch nthWord)

def OutsideBody (sp p : BitVec 64) : Prop :=
  64 ≤ (p - (sp - 64#64)).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

structure BodyFrame (s out : Arm64.State) : Prop where
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  outside : ∀ p, OutsideBody s.sp p → out.mem.cells p = s.mem.cells p

theorem BodyFrame.trans {s m out : Arm64.State} (a : BodyFrame s m) (b : BodyFrame m out) :
    BodyFrame s out := by
  refine ⟨b.stack.trans a.stack, b.destination.trans a.destination, ?_⟩
  intro p hp
  exact (b.outside p (a.stack.symm ▸ hp)).trans (a.outside p hp)

theorem CallSite.frame_bytes (site : CallSite) (s out : Arm64.State)
    (effect : SerialResult (site.callee s) out) {p : BitVec 64} (outside : OutsideBody s.sp p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨outPtr, _, _, _, prepSP, prepMem, _⟩ := site.prepare_effect s
  have mem : (site.callee s).mem = s.mem := (site.memory _).trans prepMem
  have sp : (site.callee s).sp = s.sp := (site.enter_stack _).trans prepSP
  have outAddr : (site.callee s).readReg64 .x0 = s.sp + 32#64 :=
    (site.enter_keeps _ (by decide : (0#5 : BitVec 5) ≠ 30#5)).trans outPtr
  have stores (m : Arm64.Memory) (p : BitVec 64) (w : Crypto.X25519.Add.Words) :
      storeWords m p w = writeWords m p (nthWord w) 4 := by simp [storeWords, writeWords, nthWord]
  rw [effect.memory, outAddr, stores, writeWords_outside _ _ _ _ _ outside.2, stackImage, scratch, sp,
    writeWords_outside _ _ _ _ _ outside.1, mem]

private theorem table_destination (s : Arm64.State) : (runDecoded exponentTest s).readReg64 .x19 = s.readReg64 .x19 := by
  let ready := runDecoded beforeExponentBranch s
  have keep := decoded_register_frame nativeSaved beforeExponentBranch s (by decide +kernel)
  have held : ready.readReg64 .x19 = s.readReg64 .x19 := keep.regs 19#5 (by decide)
  change (execute skipProduct (execute variableShift ready)).readReg64 .x19 = _
  rw [skip_effect]
  split
  · rw [reg_advance, shift_effect, reg_advance]
    exact held
  · rw [reg_set_pc, shift_effect, reg_advance]
    exact held

private theorem latch_destination (s : Arm64.State) : (runDecoded advanceRound s).readReg64 .x19 = s.readReg64 .x19 :=
  (decoded_register_frame (fun r => r == 19) advanceRound s (by decide +kernel)).regs 19#5 (by decide)

theorem round_frame {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x44#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (res : RoundResources s i) : BodyFrame s (runRound s i) := by
  obtain ⟨⟨_, square⟩, first, _, squarePC, sqSP, sqDst, counter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live res.square
  have sqFrame : BodyFrame s (productCall .square s) :=
    ⟨sqSP, sqDst, fun _ => CallSite.square.frame_bytes s _ first⟩
  have atTable : (productCall .square s).pc = base + 0x54#64 := by
    rw [show (productCall .square s).pc = _ from squarePC, BitVec.add_assoc]
    rfl
  have stable := table_stack _ i.isLt (counter.trans index) res.tableRead res.tableWord
  have tableFrame : BodyFrame (productCall .square s) (afterSquare s) :=
    ⟨stable.1, table_destination _, fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) stable.2⟩
  have stages := sqFrame.trans tableFrame
  have products : BodyFrame s (afterProducts s i) := by
    unfold afterProducts
    split
    · rename_i chosen
      obtain ⟨⟨_, table⟩, branch⟩ := table_replay _ i.isLt atTable (counter.trans index)
        (square.keeps_code loaded) square.final_running res.tableRead res.tableWord
      have atCall : (afterSquare s).pc = base + 0x68#64 := by simpa only [chosen, if_true] using branch
      have path := square.append table
      obtain ⟨_, effect, _, _, sp, dst, _⟩ :=
        CallSite.multiply.runMultiply atCall (path.keeps_code loaded) (path.keeps_code mulLoaded)
          path.final_running (res.multiply chosen)
      exact stages.trans ⟨sp, dst, fun _ => CallSite.multiply.frame_bytes _ _ effect⟩
    · exact stages
  have latch := latch_stack (afterProducts s i)
  exact products.trans ⟨latch.1, latch_destination _,
    fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) latch.2⟩

theorem loop_frame {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x44#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (res : LoopResources n fits s) :
    BodyFrame s (runLoop n fits s) := by
  induction n generalizing s with
  | zero =>
    exact round_frame s ⟨0, fits⟩ pc index loaded mulLoaded live res
  | succ n ih =>
    obtain ⟨round, more⟩ := res
    have good := round_frame s ⟨n + 1, fits⟩ pc index loaded mulLoaded live round
    obtain ⟨⟨_, path⟩, atHead, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc index loaded mulLoaded live round
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact good.trans (ih _ (by omega) (by simpa using atHead) next
      (path.keeps_code loaded) (path.keeps_code mulLoaded) path.final_running more)

end Crypto.X25519.Invert.ARM64
