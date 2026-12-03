import Proofs.Poly1305.RISCV64AeadLinked
import Proofs.Poly1305.RISCV64SailLinkedSchedule
import Proofs.ChaCha20.RISCV64SailBlockSchedule
import Proofs.ChaCha20.RISCV64SailLinkedSchedule

namespace Crypto.RISCV64.SailPort

open Crypto.RISCV64 (Addr Access CPU MemorySchedule)
open LeanRV64D

theorem OpSchedule.append {α : Type} {project : Nat × instruction → Option α}
    {width : α → Nat} {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {m next last : Machine} {s middle out : CPU}
    {front back : List (List Access)}
    (head : OpSchedule project width apply observe env tick m s front next middle)
    (tail : OpSchedule project width apply observe env (tick + front.length) next middle back last out) :
    OpSchedule project width apply observe env tick m s (front ++ back) last out := by
  induction head with
  | nil => exact tail
  | @cons tick m next last s middle op ast rest decoded projection step head ih =>
    apply OpSchedule.cons decoded projection step
    apply ih
    simpa only [List.length_cons, show tick + (rest.length + 1) = tick + 1 + rest.length by omega] using tail

end Crypto.RISCV64.SailPort

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open LeanRV64D

/-- Placement of instruction bytes and data in each of the concrete AEAD
    schedule's linked Poly1305 or ChaCha20 fragments. -/
inductive AeadScheduleFacts {mode : AeadMode} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} :
    {tick : Nat} → {s : CPU} → {events : List (List Access)} → {out : CPU} →
    AeadSchedule mode base env tick s events out → Prop where
  | poly {tick : Nat} {s out : CPU} {events : List (List Access)}
      {path : LinkedSchedule (aeadRoutines mode) base env tick s events out}
      (facts : LinkedScheduleFacts path) : AeadScheduleFacts (.poly path)
  | block {tick : Nat} {s out : CPU} {events : List (List Access)}
      {ops : List Crypto.ChaCha20.RISCV64.Op}
      {path : Crypto.ChaCha20.RISCV64.ScheduledBlockExecution
        (routineAddress base .chaCha20) env tick s ops events out}
      (facts : Crypto.ChaCha20.RISCV64.SailScheduleFacts (routineAddress base .chaCha20) env tick s ops) :
      AeadScheduleFacts (.block path)
  | cipher {tick : Nat} {s out : CPU} {events : List (List Access)}
      {ops : List Crypto.ChaCha20.RISCV64.Op}
      {path : Crypto.ChaCha20.RISCV64.ScheduledLinkedExecution
        (routineAddress base .chaCha20) env tick s ops events out}
      (facts : Crypto.ChaCha20.RISCV64.SailLinkedScheduleFacts (routineAddress base .chaCha20) env tick s ops) :
      AeadScheduleFacts (.cipher path)
  | append {tick : Nat} {s next out : CPU} {front back : List (List Access)}
      {head : AeadSchedule mode base env tick s front next}
      {tail : AeadSchedule mode base env (tick + front.length) next back out}
      (first : AeadScheduleFacts head) (last : AeadScheduleFacts tail) :
      AeadScheduleFacts (.append head tail)

theorem chacha_schedule_to_poly
    (projection : ∀ bytes ast op, chachaInstruction (bytes, ast) = some op →
      polyInstruction (bytes, ast) = some (.core op))
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {m last : Machine}
    {s out : CPU} {events : List (List Access)}
    (path : OpSchedule chachaInstruction Crypto.ChaCha20.RISCV64.Op.width
      Crypto.ChaCha20.RISCV64.Op.step Crypto.ChaCha20.RISCV64.Op.accesses env tick m s events last out) :
    OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events last out := by
  induction path with
  | nil tick m s => exact .nil tick m s
  | @cons _ _ _ _ _ _ op _ _ decoded projected actual _ ih =>
    exact OpSchedule.cons (op := Op.core op) decoded (projection _ _ _ projected) actual ih

set_option maxRecDepth 16384 in
theorem AeadSchedule.to_sail {mode : AeadMode} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)}
    (path : AeadSchedule mode base env tick s events out) (facts : AeadScheduleFacts path)
    (projection : ∀ bytes ast op, chachaInstruction (bytes, ast) = some op →
      polyInstruction (bytes, ast) = some (.core op))
    (polyValid : ∀ r ∈ aeadRoutines mode,
      ((routineInstructions r).all fun bytes => (decodeChunk bytes).any validPoly) = true)
    (polyCert : ∀ (m : Machine) r, r ∈ aeadRoutines mode → ∀ n, DecodeProfile m →
      n < (routineInstructions r).length →
      ChunkImageDecodeAt polyInstruction decodeChunk (routineInstructions r) m n)
    (blockValid : (Crypto.ChaCha20.RISCV64.blockInstructions.all
      fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true)
    (xorValid : ((Crypto.ChaCha20.RISCV64.blockInstructions ++ Crypto.ChaCha20.RISCV64.xorInstructions).all
      fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true)
    (blockCert : ∀ (m : Machine) n, DecodeProfile m → n < Crypto.ChaCha20.RISCV64.blockInstructions.length →
      ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.blockInstructions m n)
    (xorCert : ∀ (m : Machine) n, DecodeProfile m → n < Crypto.ChaCha20.RISCV64.xorInstructions.length →
      ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk Crypto.ChaCha20.RISCV64.xorInstructions m n)
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ actual, OpSchedule polyInstruction Op.width Op.step Op.accesses env tick m s events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree m actual := by
  induction facts generalizing m with
  | @poly tick s out events run facts =>
    exact run.to_sail facts polyValid polyCert board view
  | @block tick s out events ops run facts =>
    obtain ⟨actual, path, related, stable⟩ := run.to_sail facts blockValid blockCert board view
    exact ⟨actual, chacha_schedule_to_poly projection path, related, stable⟩
  | @cipher tick s out events ops run facts =>
    obtain ⟨actual, path, related, stable⟩ := run.to_sail facts xorValid blockCert xorCert board view
    exact ⟨actual, chacha_schedule_to_poly projection path, related, stable⟩
  | @append tick s mid out front back head tail _ _ ihHead ihTail =>
    obtain ⟨first, run, related, stable⟩ := ihHead board view
    obtain ⟨last, finish, agreement, system⟩ := ihTail (board.of_system stable) related
    exact ⟨last, run.append finish, agreement, stable.trans system⟩

namespace CryptoFrames

private theorem poly {routines : List CallRoutine} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)}
    (run : LinkedSchedule routines base env tick s events out) : ScheduledCodeFrame env tick s out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @step tick s out r op events member fetched granted _ ih =>
    exact .step (op.permissions _) (fun p executable => op.protected_cell _ p granted (by simp [executable])) ih

private theorem block {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {ops : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.ChaCha20.RISCV64.ScheduledBlockExecution base env tick s ops events out) :
    ScheduledCodeFrame env tick s out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @step tick s out op tail events fetched granted _ ih =>
    exact .step (op.perm _) (fun p executable => op.protected _ p granted (by simp [executable])) ih

private theorem cipher {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {ops : List Crypto.ChaCha20.RISCV64.Op} {events : List (List Access)}
    (run : Crypto.ChaCha20.RISCV64.ScheduledLinkedExecution base env tick s ops events out) :
    ScheduledCodeFrame env tick s out := by
  induction run with
  | nil tick s => exact .nil tick s
  | @step tick s out op tail events fetched granted _ ih =>
    exact .step (op.perm _) (fun p executable => op.protected _ p granted (by simp [executable])) ih

end CryptoFrames

open Crypto.ChaCha20.RISCV64 (blockInstructions xorInstructions xorOffset)
open Crypto.ChaCha20 (atByte)

set_option maxRecDepth 16384 in

theorem AeadSchedule.placement {mode : AeadMode} {base : Addr}
    {P : Addr → Prop} {env : MemorySchedule P} {tick : Nat} {s out : CPU}
    {events : List (List Access)}
    (path : AeadSchedule mode base env tick s events out)
    (poly : ∀ r ∈ aeadRoutines mode, ScheduledCode env (routineInstructions r) (routineAddress base r) s)
    (block : ScheduledCode env blockInstructions (routineAddress base .chaCha20) s)
    (cipher : ScheduledCode env xorInstructions (atByte (routineAddress base .chaCha20) xorOffset) s)
    (data : ∀ e ∈ events, ∀ a ∈ e, a.isData = true → RAMWindow a.span.1 a.span.2) :
    AeadScheduleFacts path ∧
      (∀ {chunks address}, ScheduledCode env chunks address s → ScheduledCode env chunks address out) := by
  induction path with
  | poly run =>
    exact ⟨.poly (path := run) (run.placement (fun r h => (poly r h).image) (fun r h => (poly r h).place)
      (fun r h => (poly r h).held) (fun tick cpu r h => (poly r h).executable tick cpu) data),
      fun image => (CryptoFrames.poly run).keep image⟩
  | block run =>
    exact ⟨.block (path := run) (run.placement block.image block.place block.held block.executable data),
      fun image => (CryptoFrames.block run).keep image⟩
  | cipher run =>
    have exec' : ∀ tick cpu address n, cpu.mem.canExec address n = true →
        (address, n) ∈ [(routineAddress base .chaCha20, Crypto.Keccak256.byteLength blockInstructions + 2),
          (atByte (routineAddress base .chaCha20) xorOffset, Crypto.Keccak256.byteLength xorInstructions + 2)] →
        (env.advance tick cpu).canExec address n = true := by
      intro tick cpu address n current member
      simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact block.executable tick cpu current
      · exact cipher.executable tick cpu current
    exact ⟨.cipher (path := run) (run.placement ⟨block.image, cipher.image⟩ ⟨block.place, cipher.place⟩
      block.held cipher.held exec' data), fun image => (CryptoFrames.cipher run).keep image⟩
  | append head tail ihHead ihTail =>
    obtain ⟨a, keepA⟩ := ihHead poly block cipher (fun e h => data e (List.mem_append_left _ h))
    obtain ⟨b, keepB⟩ := ihTail (fun r h => keepA (poly r h)) (keepA block) (keepA cipher)
      (fun e h => data e (List.mem_append_right _ h))
    exact ⟨.append a b, fun code => keepB (keepA code)⟩

end Crypto.Poly1305.RISCV64
