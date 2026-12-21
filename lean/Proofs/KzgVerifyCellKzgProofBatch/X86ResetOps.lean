import Proofs.KzgVerifyCellKzgProofBatch.X86ShiftPair
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
open Native (checkSequence replay_sequence eventsFor)

abbrev PrefixPath (c : Context) :=
  Crypto.X86_64.Linked.LinkedReplay (Native.family (Calls.bytes c.adx .verify) c.base) c.auth

inductive Block where
  | setup | index

def offset : Block → Nat
  | .setup => 1297
  | .index => 1313

def code : Block → List Instr
  | .setup => [leaWord .rdi .r15 262240 7,⟨.mov .d (.reg .rcx) (.imm 2048),5⟩,
    ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
  | .index => [⟨.mov .q (.mem (fromReg .rsp 104)) (.imm 0),9⟩]

def checked (adx : Bool) (b : Block) :=
  checkSequence (Calls.bytes adx .verify) (offset b) (code b)

theorem blocks_linked (adx : Bool) (b : Block) : checked adx b = true := by
  cases b <;> cases adx <;> decide +kernel

def Grants (c : Context) (b : Block) (s : Cpu) :=
  Native.Rights c.auth s (code b)

theorem blocks_replay {c : Context} (b : Block) (s : Cpu)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    PrefixPath c s (eventsFor (code b) s) (execute (code b) s) := by
  obtain ⟨_,path,_,events⟩ := replay_sequence (off := offset b) (ops := code b)
    (blocks_linked c.adx b) pc c.text image grants
  rwa [events] at path

open X86 Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)

open Clear (repeatByte writes Path family)
variable {c : Context} {s : Cpu}

theorem linked (adx : Bool) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (Calls.bytes adx .verify) 1311 = some repeatByte := by
  cases adx <;> decide +kernel

theorem replay (pc : s.rip = c.base + 1311#64) (image : Installed c s)
    (live : s.ms = none) (grant : PermittedAccesses c.auth s repeatByte (writes s)) :
    Path c s [(s.rip,repeatByte,writes s)] (X86.step repeatByte s) :=
  .step (family := family (Calls.bytes c.adx .verify) c.base) (r := none)
    live (fetch_loaded image (off := 1311) pc (by decide) (linked c.adx)) rfl rfl grant (.nil _)

#print axioms linked
#print axioms replay
#print axioms blocks_linked
#print axioms blocks_replay
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Reset
