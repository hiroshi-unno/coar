; ModuleID = 'assume_in_region_true.c'
source_filename = "assume_in_region_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @w(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  call void @__VERIFIER_atomic_begin(), !dbg !22
  store i32 1, ptr @x, align 4, !dbg !23
  call void @__VERIFIER_assume(i32 noundef 0), !dbg !24
  call void @__VERIFIER_atomic_end(), !dbg !25
  ret ptr null, !dbg !26
}

declare void @__VERIFIER_atomic_begin() #1

declare void @__VERIFIER_assume(i32 noundef) #1

declare void @__VERIFIER_atomic_end() #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !27 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !30, !DIExpression(), !34)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @w, ptr noundef null) #3, !dbg !35
  %4 = load i32, ptr @x, align 4, !dbg !36
  %5 = icmp eq i32 %4, 1, !dbg !38
  br i1 %5, label %6, label %7, !dbg !39

6:                                                ; preds = %0
  call void @reach_error(), !dbg !40
  br label %7, !dbg !40

7:                                                ; preds = %6, %0
  ret i32 0, !dbg !41
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare void @reach_error() #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 8, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "assume_in_region_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "3726606af728f3c422d0237e8a9d814f")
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
!15 = distinct !DISubprogram(name: "w", scope: !3, file: !3, line: 9, type: !16, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 9, type: !18)
!21 = !DILocation(line: 9, column: 15, scope: !15)
!22 = !DILocation(line: 10, column: 3, scope: !15)
!23 = !DILocation(line: 11, column: 5, scope: !15)
!24 = !DILocation(line: 12, column: 3, scope: !15)
!25 = !DILocation(line: 13, column: 3, scope: !15)
!26 = !DILocation(line: 14, column: 3, scope: !15)
!27 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 16, type: !28, scopeLine: 16, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!28 = !DISubroutineType(types: !29)
!29 = !{!5}
!30 = !DILocalVariable(name: "t", scope: !27, file: !3, line: 17, type: !31)
!31 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !32, line: 27, baseType: !33)
!32 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!33 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!34 = !DILocation(line: 17, column: 13, scope: !27)
!35 = !DILocation(line: 18, column: 3, scope: !27)
!36 = !DILocation(line: 19, column: 7, scope: !37)
!37 = distinct !DILexicalBlock(scope: !27, file: !3, line: 19, column: 7)
!38 = !DILocation(line: 19, column: 9, scope: !37)
!39 = !DILocation(line: 19, column: 7, scope: !27)
!40 = !DILocation(line: 19, column: 15, scope: !37)
!41 = !DILocation(line: 20, column: 3, scope: !27)
