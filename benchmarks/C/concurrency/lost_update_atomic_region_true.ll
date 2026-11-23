; ModuleID = 'lost_update_atomic_region_true.c'
source_filename = "lost_update_atomic_region_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @inc(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  call void @__VERIFIER_atomic_begin(), !dbg !22
  %3 = load i32, ptr @x, align 4, !dbg !23
  %4 = add nsw i32 %3, 1, !dbg !24
  store i32 %4, ptr @x, align 4, !dbg !25
  call void @__VERIFIER_atomic_end(), !dbg !26
  ret ptr null, !dbg !27
}

declare void @__VERIFIER_atomic_begin() #1

declare void @__VERIFIER_atomic_end() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !28 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !31, !DIExpression(), !35)
    #dbg_declare(ptr %3, !36, !DIExpression(), !37)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !38
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !39
  %6 = load i32, ptr %2, align 4, !dbg !40
  %7 = call i32 @pthread_join(i32 noundef %6, ptr noundef null), !dbg !41
  %8 = load i32, ptr %3, align 4, !dbg !42
  %9 = call i32 @pthread_join(i32 noundef %8, ptr noundef null), !dbg !43
  %10 = load i32, ptr @x, align 4, !dbg !44
  %11 = icmp ne i32 %10, 2, !dbg !46
  br i1 %11, label %12, label %13, !dbg !47

12:                                               ; preds = %0
  call void @reach_error(), !dbg !48
  br label %13, !dbg !48

13:                                               ; preds = %12, %0
  ret i32 0, !dbg !49
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "lost_update_atomic_region_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "6a40d464994f0b46c73df895f2d5f0de")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.7 (6ubuntu3)"}
!15 = distinct !DISubprogram(name: "inc", scope: !3, file: !3, line: 7, type: !16, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 7, type: !18)
!21 = !DILocation(line: 7, column: 17, scope: !15)
!22 = !DILocation(line: 8, column: 3, scope: !15)
!23 = !DILocation(line: 9, column: 7, scope: !15)
!24 = !DILocation(line: 9, column: 9, scope: !15)
!25 = !DILocation(line: 9, column: 5, scope: !15)
!26 = !DILocation(line: 10, column: 3, scope: !15)
!27 = !DILocation(line: 11, column: 3, scope: !15)
!28 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 13, type: !29, scopeLine: 13, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!29 = !DISubroutineType(types: !30)
!30 = !{!5}
!31 = !DILocalVariable(name: "t1", scope: !28, file: !3, line: 14, type: !32)
!32 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !33, line: 27, baseType: !34)
!33 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!34 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!35 = !DILocation(line: 14, column: 13, scope: !28)
!36 = !DILocalVariable(name: "t2", scope: !28, file: !3, line: 14, type: !32)
!37 = !DILocation(line: 14, column: 17, scope: !28)
!38 = !DILocation(line: 15, column: 3, scope: !28)
!39 = !DILocation(line: 16, column: 3, scope: !28)
!40 = !DILocation(line: 17, column: 16, scope: !28)
!41 = !DILocation(line: 17, column: 3, scope: !28)
!42 = !DILocation(line: 18, column: 16, scope: !28)
!43 = !DILocation(line: 18, column: 3, scope: !28)
!44 = !DILocation(line: 19, column: 7, scope: !45)
!45 = distinct !DILexicalBlock(scope: !28, file: !3, line: 19, column: 7)
!46 = !DILocation(line: 19, column: 9, scope: !45)
!47 = !DILocation(line: 19, column: 7, scope: !28)
!48 = !DILocation(line: 19, column: 15, scope: !45)
!49 = !DILocation(line: 20, column: 3, scope: !28)
