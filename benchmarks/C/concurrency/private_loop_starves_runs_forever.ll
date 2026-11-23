; ModuleID = 'private_loop_starves_runs_forever.c'
source_filename = "private_loop_starves_runs_forever.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

@x = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @once(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
  store i32 1, ptr @x, align 4, !dbg !22
  ret ptr null, !dbg !23
}

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @spin(ptr noundef %0) #0 !dbg !24 {
  %2 = alloca ptr, align 4
  %3 = alloca i32, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !25, !DIExpression(), !26)
    #dbg_declare(ptr %3, !27, !DIExpression(), !28)
  store i32 0, ptr %3, align 4, !dbg !28
  br label %4, !dbg !29

4:                                                ; preds = %1, %4
  %5 = load i32, ptr %3, align 4, !dbg !30
  %6 = sub nsw i32 1, %5, !dbg !32
  store i32 %6, ptr %3, align 4, !dbg !33
  br label %4, !dbg !29, !llvm.loop !34
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !36 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !39, !DIExpression(), !43)
    #dbg_declare(ptr %3, !44, !DIExpression(), !45)
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @once, ptr noundef null) #2, !dbg !46
  %5 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @spin, ptr noundef null) #2, !dbg !47
  ret i32 0, !dbg !48
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "private_loop_starves_runs_forever.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "a303b6ce3de090f05f1d8f97954d9c18")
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
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "once", scope: !3, file: !3, line: 7, type: !16, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "a", arg: 1, scope: !15, file: !3, line: 7, type: !18)
!21 = !DILocation(line: 7, column: 18, scope: !15)
!22 = !DILocation(line: 8, column: 5, scope: !15)
!23 = !DILocation(line: 9, column: 3, scope: !15)
!24 = distinct !DISubprogram(name: "spin", scope: !3, file: !3, line: 11, type: !16, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!25 = !DILocalVariable(name: "a", arg: 1, scope: !24, file: !3, line: 11, type: !18)
!26 = !DILocation(line: 11, column: 18, scope: !24)
!27 = !DILocalVariable(name: "i", scope: !24, file: !3, line: 12, type: !5)
!28 = !DILocation(line: 12, column: 7, scope: !24)
!29 = !DILocation(line: 13, column: 3, scope: !24)
!30 = !DILocation(line: 14, column: 13, scope: !31)
!31 = distinct !DILexicalBlock(scope: !24, file: !3, line: 13, column: 13)
!32 = !DILocation(line: 14, column: 11, scope: !31)
!33 = !DILocation(line: 14, column: 7, scope: !31)
!34 = distinct !{!34, !29, !35}
!35 = !DILocation(line: 15, column: 3, scope: !24)
!36 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 18, type: !37, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!37 = !DISubroutineType(types: !38)
!38 = !{!5}
!39 = !DILocalVariable(name: "t1", scope: !36, file: !3, line: 19, type: !40)
!40 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !41, line: 27, baseType: !42)
!41 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!42 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!43 = !DILocation(line: 19, column: 13, scope: !36)
!44 = !DILocalVariable(name: "t2", scope: !36, file: !3, line: 19, type: !40)
!45 = !DILocation(line: 19, column: 17, scope: !36)
!46 = !DILocation(line: 20, column: 3, scope: !36)
!47 = !DILocation(line: 21, column: 3, scope: !36)
!48 = !DILocation(line: 22, column: 3, scope: !36)
