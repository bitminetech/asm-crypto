import Proofs.AES128GCMAD.Code
import Proofs.AES128GCMAE.X86HashEffects
import Proofs.X86_64.LinkedExecution

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.AES128GCMAE.X86_64 (decodeChunk hashObserve hash_memory_effect hash_platform)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event MemoryEffect ObservedByte ReadsAgree)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.AES128CTR.X86_64 (CtrRoutine CtrLocalForm CtrNativeRun ctrAccesses ctr_accesses_overlay)

inductive Image
  | wrapper
  | cipher (routine : CtrRoutine)
  | hash

def aesBase (base : Val) : Val := base - 0x2b0#64
def hashBase (base : Val) : Val := base + BitVec.ofNat 64 ghashOffset

def Image.bytes : Image → List (Array UInt8)
  | .wrapper => instructions
  | .cipher routine => routine.bytes
  | .hash => AES128GHASH.X86_64.imageBytes

def Image.address (base : Val) : Image → Val
  | .wrapper => base
  | .cipher routine => routine.address (aesBase base)
  | .hash => hashBase base

def Image.decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | .cipher _ => Crypto.AES128CTR.X86_64.decodeChunk
  | .hash => x86DecodeGhash

def Image.observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper | .cipher _ => ctrAccesses
  | .hash => hashObserve

def Image.form : Image → Instr → Prop
  | .wrapper | .cipher _ => CtrLocalForm
  | .hash => AES128GHASH.X86_64.LocalForm

def family (base : Val) : Family Image where
  bytes := Image.bytes
  address := Image.address base
  decoder := Image.decoder
  form := Image.form
  observes := Image.observes
  observes_overlay r s m i := by cases r <;> first | apply ctr_accesses_overlay | apply AES128GHASH.X86_64.accesses_overlay
  memory_effect {r i} form s m data live seen reads := by
    cases r
    case hash => exact hash_memory_effect form s m data live seen reads
    all_goals exact CtrLocalForm.memory_effect form s m data live seen reads
  platform {r i} form s live := by
    cases r
    case hash => exact hash_platform form s live
    all_goals exact CtrLocalForm.platform form s live

def ImagesLoaded (base : Val) (s : Cpu) : Prop := ∀ image : Image, loaded image.bytes (image.address base) s

def ImagesAllowed (base : Val) (authority : Authority) :=
  ∀ image : Image, Crypto.X86_64.Linked.CodeAuthority image.bytes (image.address base) authority

theorem ImagesLoaded.kept {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (loaded : ImagesLoaded base s) (permitted : ImagesAllowed base authority) (run : LinkedReplay (family base) authority s events out) :
    ImagesLoaded base out := fun r => run.keeps_code (permitted r) (loaded r)

theorem cipher_path {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (run : CtrNativeRun (aesBase base) authority s events out) : LinkedReplay (family base) authority s events out := by
  induction run with
  | nil => exact .nil _
  | @step s out r i events data live fetched form seen grants _ ih =>
    exact @LinkedReplay.step Image (family base) authority s out (.cipher r) i events data live fetched form seen grants ih

theorem hash_path {base : Val} {authority : Authority} {s out : Cpu} {program : List Instr} {events : List Event}
    (run : AES128GHASH.X86_64.Replay (hashBase base) authority s program events out) :
    LinkedReplay (family base) authority s events out := by
  induction run with
  | nil => exact .nil _
  | @step s out i program events data live _ fetched form seen grants _ ih =>
    exact @LinkedReplay.step Image (family base) authority s out .hash i events data live fetched form seen grants ih

theorem path_frame {base : Val} {authority : Authority} {s out : Cpu} {events : List Event}
    (run : LinkedReplay (family base) authority s events out) (p : Val)
    (outside : ∀ e ∈ events, ¬ObservedByte e.2.2 true p) : out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step s out r i events data live _ form seen _ _ ih =>
    obtain ⟨effect, touched, effectMem, _⟩ := (family base).memory_effect form s s.mem data live seen (fun _ _ => rfl)
    have stable : (step i s).mem.read p = s.mem.read p := by
      rw [effectMem]
      exact effect.frame _ _ (fun written => outside (s.rip, i, data) List.mem_cons_self (touched p written))
    exact (ih (fun e h => outside e (List.mem_cons_of_mem _ h))).trans stable

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

theorem path_of_child {base : Val} {authority : Authority} {scope : BorrowScope} {s out : Cpu} {events : List Event}
    (run : LinkedReplay (family base) (childAuthority authority scope) s events out) :
    LinkedReplay (family base) authority s events out := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants _ ih =>
    refine .step live fetched form seen ⟨fun p hit => ⟨(grants.1 p hit).1, (grants.1 p hit).2.1⟩, ?_⟩ ih
    intro a occurs p within
    obtain ⟨canonical, authorized⟩ := grants.2 a occurs p within
    refine ⟨canonical, ?_⟩
    cases writes : a.write <;> simp only [writes, Bool.false_eq_true, if_false, if_true, childAuthority] at authorized ⊢
    all_goals exact authorized.1

end Crypto.AES128GCMAD.X86_64
