import Proofs.BlsSkToPk.ARMResources
import Proofs.BlsSkToPk.Parsed

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsSecretKey.ARM64 (pool Reads observations trace_observations native_trace)
open Crypto.P256.ModAdd.ARM64 (readLimbs WriteBlock)
open Crypto.Kzg.FrSub (modulusWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

variable {base : Address} {s t : State}

structure Ready (base : Address) (t : State) : Prop where
  pc : t.pc = secretBase base
  live : t.status = .Running
  code : (BlsSecretKey.ARM64.image (secretBase base)).CodeLoaded t.mem
  input : Reads t.mem (t.readReg64 .x0)
  constant : Reads t.mem (pool t)
  literal : readLimbs t.mem (pool t) = modulusWords
  writable : WriteBlock t.mem (t.readReg64 .x1)

theorem ready (r : Resources base s) (h : Launched base s t)
    (run : LinkedExecution (imageAt base) s (launchTrace base s.sp) t) : Ready base t := by
  have pc : t.pc = secretBase base := h.pc
  have ptr : pool t = (table base).base := by rw [pool,pc]; rfl
  have fits : 1952 + 32 ≤ (layoutAt s).bytes := by change 1952 + 32 ≤ 2368; decide
  have bound (i : Fin 4) : 8 * i.val + 8 ≤ 32 := by have := i.isLt; omega
  refine ⟨pc,h.live.trans r.live,run.keeps_code r.secretLoaded,?_,?_,?_,?_⟩
  · rw [h.input]
    intro i
    exact keeps_read run _ _ (caller_region_read _ _ r.inputValid r.inputRead _ _ (bound i))
  · rw [ptr]
    intro i
    exact keeps_read run _ _ (caller_region_read _ _ r.tableValid r.tableRead _ _ (bound i))
  · rw [ptr,← r.modulus]
    have same (p : Address) (hit : (table base).Contains p) : t.mem.cells p = s.mem.cells p :=
      h.outside r.good p (fun stack => r.stackSeparate p stack (.inr (.inr (.inr (.inl hit)))))
    have eq := Crypto.P256.PointLoad.read_limbs_on r.tableValid same 0 (by change 0+32 ≤ 32; decide)
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using eq
  · rw [h.scalar]
    have v : (layoutAt s).scalar.Valid := r.good.extent _ _ fits
    have words (i : Fin 4) := keeps_write run _ _ (caller_region_write _ _ v
      (fun p hit => r.stackWrite p (r.good.inside _ _ fits p hit)) _ _ (bound i))
    simp only [Stack.scalar_eq] at words
    exact ⟨by simpa using words 0,by simpa using words 1,by simpa using words 2,by simpa using words 3⟩

def parsedState (base : Address) (s : State) := secretOut (launch base s)

def parseTrace (base : Address) (s : State) :=
  launchTrace base s.sp ++ observations (accepted (key s)) (secretBase base)
    (layoutAt s).low (s.readReg64 .x0) (layoutAt s).low (Child.secret.link base)

structure Decided (base : Address) (s u : State) : Prop where
  pc : u.pc = base + 52#64
  result : u.readReg64 .x0 = status (key s)
  stack : u.sp = (layoutAt s).low
  live : u.status = .Running
  output : u.readReg64 .x20 = s.readReg64 .x1
  memory : Parsed (key s) (layoutAt s) (launch base s).mem u.mem

theorem parse_path (r : Resources base s) :
    LinkedExecution (imageAt base) s (parseTrace base s) (parsedState base s) ∧
    Decided base s (parsedState base s) := by
  let t := launch base s
  have h : Launched base s t := launch_effect base s r.pc r.aligned r.frameAligned r.writable
  have first := launch_path r
  have c : Ready base t := ready r h first
  have k := h.key_eq r.good r.inputValid r.inputAway
  obtain ⟨e,path⟩ := native_trace c.pc c.live c.code c.input c.constant c.literal c.writable
    (accepted (key t)) (accepted_iff _)
  have obs := path.decoded_events.trans (trace_observations t c.pc c.input c.constant c.literal c.writable
    (accepted (key t)) (accepted_iff _))
  rw [h.stack,h.input,h.scalar,h.link,k] at obs
  have run := embed_secret (base := base) path
  rw [obs] at run
  obtain ⟨pc,result,sp,live,output,m⟩ := secret_effect t c.input c.constant c.literal c.writable
  rw [h.scalar] at m
  have v : (layoutAt s).scalar.Valid := r.good.extent 1952 32 (by change 1952 + 32 ≤ 2368; decide)
  exact ⟨first.append run,pc.trans h.link,result.trans (congrArg status k),sp.trans h.stack,
    live.trans c.live,output.trans h.output,parse_spec v k m⟩

end Crypto.BlsSkToPk.ARM64
